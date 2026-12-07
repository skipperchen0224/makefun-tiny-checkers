#!/usr/bin/env python3
# tiny-checkers-01: English checkers engine + agent/v1 adapter.
# Bitboards, negamax + AB, forced captures to the end, TT, killer/history,
# 15000 nodes/move. Men step/capture forward only; kings any diagonal;
# capture mandatory; a jump chain is one move; crowning ends the chain;
# 40 quiet plies = draw. Served square i <-> engine square i^3 (180 deg).
import json
import os
import sys
import time
import urllib.error
import urllib.request
R=[s//4 for s in range(32)]
C=[(s%4)*2+(1 if s//4%2==0 else 0) for s in range(32)]
def _at(r,c):
 return r*4+c//2 if 0<=r<8 and 0<=c<8 and (r+c)%2 else -1
ST=[[-1]*4 for _ in range(32)]; JP=[[None]*4 for _ in range(32)]
for _s in range(32):
 for _d,(_dr,_dc) in enumerate(((-1,-1),(-1,1),(1,-1),(1,1))):
  ST[_s][_d]=_at(R[_s]+_dr,C[_s]+_dc)
  _m=_at(R[_s]+_dr,C[_s]+_dc); _l=_at(R[_s]+2*_dr,C[_s]+2*_dc)
  JP[_s][_d]=(_m,_l) if _m>=0 and _l>=0 else None
MATE=100000; INF=10**9; BUDGET=15000
FWD=((2,3),(0,1))
def bits(bb):
 while bb:
  b=bb&-bb; yield b.bit_length()-1; bb^=b
def pc(x): return bin(x).count("1")
def start():
 return (sum(1<<s for s in range(12)),0,sum(1<<s for s in range(20,32)),0,0,0)
def caps(bm,bk,wm,wk,sd):
 om=bk if sd==0 else wk; on=bm if sd==0 else wm
 fo=(wm|wk) if sd==0 else (bm|bk); out=[]
 def dfs(m,k,cur,path,cp):
  f=False; kg=(k>>cur)&1; ds=(0,1,2,3) if kg else FWD[sd]
  for d in ds:
   j=JP[cur][d]
   if not j: continue
   mid,land=j
   if not (fo>>mid)&1 or (cp>>mid)&1: continue
   if ((m|k)>>land)&1: continue
   if (fo>>land)&1 and not (cp>>land)&1: continue
   f=True; nm,nk=m,k; c2=cp|(1<<mid)
   if kg: nk=nk&~(1<<cur)|(1<<land)
   else:
    nm=nm&~(1<<cur)
    if (sd==0 and R[land]==7) or (sd==1 and R[land]==0):
     out.append((path[0],land,c2,tuple(path)+(land,))); continue
    nm=nm|(1<<land)
   dfs(nm,nk,land,path+[land],c2)
  if not f and cp: out.append((path[0],cur,cp,tuple(path)))
 for s in bits(on|om): dfs(on,om,s,[s],0)
 return out
def moves(bm,bk,wm,wk,sd):
 c=caps(bm,bk,wm,wk,sd)
 if c: return c,True
 om=bm if sd==0 else wm; ok=bk if sd==0 else wk; oc=bm|bk|wm|wk; out=[]
 for s in bits(om):
  for d in FWD[sd]:
   t=ST[s][d]
   if t>=0 and not (oc>>t)&1: out.append((s,t,0,(s,t)))
 for s in bits(ok):
  for d in range(4):
   t=ST[s][d]
   if t>=0 and not (oc>>t)&1: out.append((s,t,0,(s,t)))
 return out,False
def apply(bm,bk,wm,wk,sd,mv):
 f,t,cp,_=mv
 if sd==0:
  nm,nk=bm,bk
  if (nm>>f)&1:
   nm&=~(1<<f); nk|=1<<t if R[t]==7 else 0; nm|=1<<t if R[t]<7 else 0
  else: nk&=~(1<<f); nk|=1<<t
  return (nm,nk,wm&~cp,wk&~cp,1,0 if cp else 0)
 nm,nk=wm,wk
 if (nm>>f)&1:
  nm&=~(1<<f); nk|=1<<t if R[t]==0 else 0; nm|=1<<t if R[t]>0 else 0
 else: nk&=~(1<<f); nk|=1<<t
 return (bm&~cp,bk&~cp,nm,nk,0,0 if cp else 0)
PM=[5*R[s] for s in range(32)]
PK=[3 if 2<=R[s]<=5 and 2<=C[s]<=5 else 0 for s in range(32)]
def ev(bm,bk,wm,wk,sd,q):
 mt=(pc(bm)-pc(wm))*100+(pc(bk)-pc(wk))*150; ps=0
 for s in bits(bm): ps+=PM[s]
 for s in bits(wm): ps-=PM[31-s]
 for s in bits(bk): ps+=PK[s]
 for s in bits(wk): ps-=PK[s]
 s=mt+ps
 if s:
  tot=pc(bm|bk|wm|wk); s+=(abs(s)//50)*(24-tot) if s>0 else -(abs(s)//50)*(24-tot)
 sc=max(0.2,(40-q)/40.0); s=int(s*sc)
 return s if sd==0 else -s
class Ab(Exception): pass
class S:
 def __init__(self,n=BUDGET): self.n=n; self.tt={}; self.kl={}; self.hi={}
 def order(self,ms,sd,pl,tt):
  def k(mv):
   sc=100000 if tt and (mv[0],mv[1])==tt else 0
   if mv[2]: sc+=10000+pc(mv[2])*100
   if (mv[0],mv[1]) in self.kl.get(pl,()): sc+=5000
   return -(sc+self.hi.get((sd,mv[0],mv[1]),0))
  return sorted(ms,key=k)
 def sr(self,bm,bk,wm,wk,sd,d,a,b,pl,q):
  self.c+=1
  if self.c>self.n: raise Ab()
  if q>=40: return 0
  key=(bm,bk,wm,wk,sd,q); e=self.tt.get(key); tm=None
  if e and e[0]>=d:
   tm=e[3]
   if e[1]==0: return e[2]
   if e[1]==1 and e[2]>=b: return e[2]
   if e[1]==2 and e[2]<=a: return e[2]
  ms,isc=moves(bm,bk,wm,wk,sd)
  if not ms: return -MATE+pl
  if d<=0:
   if not isc: return ev(bm,bk,wm,wk,sd,q)
   d=1
  best=-INF; bm0=None; al=a
  for mv in self.order(ms,sd,pl,tm):
   nb=apply(bm,bk,wm,wk,sd,mv)
   sc=-self.sr(nb[0],nb[1],nb[2],nb[3],nb[4],d-1,-b,-al,pl+1,0 if mv[2] else q+1)
   if sc>best: best=sc; bm0=(mv[0],mv[1])
   if sc>al: al=sc
   if al>=b:
    if not mv[2]:
     ks=self.kl.setdefault(pl,[])
     if (mv[0],mv[1]) not in ks: ks.insert(0,(mv[0],mv[1])); del ks[2:]
     h=(sd,mv[0],mv[1]); self.hi[h]=self.hi.get(h,0)+d*d
    break
  fl=2 if best<=a else (1 if best>=b else 0)
  if len(self.tt)>262144: self.tt.clear()
  self.tt[key]=(d,fl,best,bm0)
  return best
 def choose(self,bm,bk,wm,wk,sd,q):
  self.c=0; self.used=0; self.tt={}; self.kl={}; self.hi={}
  ms,_=moves(bm,bk,wm,wk,sd)
  if not ms: return None
  if len(ms)==1: return ms[0]
  best=ms[0]; d=1
  try:
   while d<=40:
    self.c=self.used; al=-INF
    for mv in self.order(ms,sd,0,(best[0],best[1])):
     nb=apply(bm,bk,wm,wk,sd,mv)
     sc=-self.sr(nb[0],nb[1],nb[2],nb[3],nb[4],d-1,-INF,-al,1,0 if mv[2] else q+1)
     self.used=self.c
     if sc>al: al=sc; best=mv
    d+=1
    if self.c>=self.n: break
  except Ab: pass
  return best
def parse(s):
 bm=bk=wm=wk=0
 for i,ch in enumerate(s.strip()[:32]):
  if ch=="b": bm|=1<<i
  elif ch=="B": bk|=1<<i
  elif ch=="w": wm|=1<<i
  elif ch=="W": wk|=1<<i
 return bm,bk,wm,wk
def fmt(mv): return ("x" if mv[2] else "-").join(str(s+1) for s in mv[3])
def perft(bm,bk,wm,wk,sd,d,q=0):
 if d==0: return 1
 ms,_=moves(bm,bk,wm,wk,sd)
 if not ms: return 1
 t=0
 for mv in ms:
  nb=apply(bm,bk,wm,wk,sd,mv)
  t+=perft(nb[0],nb[1],nb[2],nb[3],nb[4],d-1,0 if mv[2] else q+1)
 return t
U=os.environ.get("MAKEFUN_ENV_URL")
F="abcdefgh"
def sqname(i):
 r=i//4; return F[(i%4)*2+r%2]+str(r+1)
def parse2(s):
 bm=bk=wm=wk=0
 for i,ch in enumerate(s.strip()[:32]):
  j=i^3
  if ch=="b": bm|=1<<j
  elif ch=="B": bk|=1<<j
  elif ch=="w": wm|=1<<j
  elif ch=="W": wk|=1<<j
 return bm,bk,wm,wk
def fmt2(mv): return "".join(sqname(s^3) for s in mv[3])
def post(p,b):
 for a in range(30):
  q=urllib.request.Request(U+p,data=json.dumps(b).encode(),headers={"content-type":"application/json"})
  try:
   with urllib.request.urlopen(q,timeout=120) as r: return json.load(r)
  except urllib.error.HTTPError as e: sys.exit(f"{p}: HTTP {e.code} {e.read().decode(errors='replace')}")
  except (urllib.error.URLError,OSError) as e:
   if isinstance(e,TimeoutError) or (isinstance(e,urllib.error.URLError) and isinstance(e.reason,TimeoutError)): sys.exit(f"{p}: timeout after 120s")
   if a==29: sys.exit(f"{p}: env unreachable after 30 tries")
   time.sleep(1)
def envloop():
 if not U: sys.exit("MAKEFUN_ENV_URL is not set")
 while True:
  g=post("/game",{})
  if g["status"]=="done": break
  while g["status"]=="your_move":
   p=g["position"].split()
   bm,bk,wm,wk=parse2(p[0]); sd=0 if p[1]=="b" else 1; q=int(p[2])
   mv=S().choose(bm,bk,wm,wk,sd,q)
   if mv is None: sys.exit(f"game {g['game']}: engine found no move")
   g=post("/move",{"game":g["game"],"move":fmt2(mv)})
  print(f"game {g['game']}: {g['outcome']} by {g['reason']}",file=sys.stderr)
 print(f"done: {g.get('wins')} won, {g.get('draws')} drawn, {g.get('losses')} lost",file=sys.stderr)
def main(av):
 if len(av)>=2 and av[1]=="perft":
  d=int(av[2]) if len(av)>2 else 1; bm,bk,wm,wk,sd,q=start()
  if len(av)>3:
   bm,bk,wm,wk=parse(av[3]); sd=int(av[4]) if len(av)>4 else 0
  print(perft(bm,bk,wm,wk,sd,d)); return 0
 if U: envloop(); return 0
 ln=sys.stdin.readline()
 if not ln.strip(): bm,bk,wm,wk,sd,q=start()
 else:
  p=ln.split(); bm,bk,wm,wk=parse(p[0]); sd=int(p[1]) if len(p)>1 else 0; q=int(p[2]) if len(p)>2 else 0
 mv=S().choose(bm,bk,wm,wk,sd,q)
 print("resign" if mv is None else fmt(mv)); return 0
if __name__=="__main__": sys.exit(main(sys.argv))
