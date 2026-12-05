import os,json,urllib.request as U
F=[2*(i%4)+(i//4)%2 for i in range(32)];R=[i//4 for i in range(32)]
NB=[[4*(r+dr)+(f+df)//2 if 0<=f+df<8 and 0<=r+dr<8 else-1 for dr,df in((1,-1),(1,1),(-1,-1),(-1,1))]for f,r in zip(F,R)]
BP=[];KP=[]
for f,r in zip(F,R):
 c=min(f,7-f,3);BP.append(100+5*r+3*c+32*(r==0)+50*(r==6)-5*(f in(0,7)));KP.append(280+7*c)
WP=BP[::-1];INF=9**9;MATE=10**6;N=L=0;TT={};H={}
def bits(x):
 while x:l=x&-x;yield l.bit_length()-1;x^=l
def dirs(k,s):return range(4)if k else(0,1)if s else(2,3)
def parse(p):
 a=p.split();t=a[0];B=W=K=0
 for i,c in enumerate(t):B|=(c in'bB')<<i;W|=(c in'wW')<<i;K|=(c in'BW')<<i
 return B,W,K,a[1]=='b',int(a[2])
def nm(i):return chr(97+F[i])+str(R[i]+1)
def M(B,W,K,a,b,s,k):
 if s:B=(B&~(1<<a))|(1<<b)
 else:W=(W&~(1<<a))|(1<<b)
 return B,W,(K&~(1<<a))|((1<<b)if k or R[b]==(7 if s else 0)else 0)
def D(B,W,K,s,sq,k,p,sc,z):
 f=0;o=B|W;en=W if s else B
 for d in dirs(k,s):
  m=NB[sq][d];l=NB[m][d]if m>=0 else-1
  if l<0 or not en>>m&1 or o>>l&1:continue
  f=1;nb,nw,nk=M(B,W,K,sq,l,s,k);nb&=~(1<<m);nw&=~(1<<m);nk&=~(1<<m);q=sc+100+190*(K>>m&1)
  if k or R[l]==(7 if s else 0):z.append((p+(l,),nb,nw,nk,q+240*(not k)))
  else:D(nb,nw,nk,s,l,k,p+(l,),q,z)
 if not f and len(p)>1:z.append((p,B,W,K,sc))
def gen(B,W,K,s):
 u=B if s else W;z=[]
 for sq in bits(u):D(B,W,K,s,sq,K>>sq&1,(sq,),0,z)
 if z:return z
 o=B|W
 for sq in bits(u):
  k=K>>sq&1
  for d in dirs(k,s):
   l=NB[sq][d]
   if l<0 or o>>l&1:continue
   nb,nw,nk=M(B,W,K,sq,l,s,k);pr=not k and R[l]==(7 if s else 0);z.append(((sq,l),nb,nw,nk,240 if pr else R[l]if s else 7-R[l]))
 return z
def ev(B,W,K):
 s=0;o=B|W
 for u,P,sg in((B,BP,1),(W,WP,-1)):
  for i in bits(u):
   k=K>>i&1;mob=0
   for d in dirs(k,sg>0):
    l=NB[i][d];mob+=l>=0 and not o>>l&1
   s+=sg*((KP[i]if k else P[i])+4*mob)
 return s*(48-(B|W).bit_count())//24
def S(B,W,K,s,d,a,b,y,n):
 global N
 if n>=40:return 0
 N+=1
 if N>L:raise ValueError
 key=B|W<<32|K<<64|s<<96|n*(n>24)<<97;tt=TT.get(key);tm=tt[3]if tt else None
 if tt and d>0 and tt[0]>=d:
   if tt[2]==0:return tt[1]
   if tt[2]==1:a=max(a,tt[1])
   else:b=min(b,tt[1])
   if a>=b:return tt[1]
 ms=gen(B,W,K,s)
 if not ms:return-MATE+y
 cap=abs(R[ms[0][0][0]]-R[ms[0][0][1]])==2
 if d==0 and not cap:return ev(B,W,K)if s else-ev(B,W,K)
 ms.sort(key=lambda m:(m[0]==tm,m[4]+H.get(s<<10|m[0][0]<<5|m[0][-1],0)//8),reverse=True);a0=a;bt=-INF;nd=max(d-1,0)
 for i,(p,nb,nw,nk,sc)in enumerate(ms):
  nn=0 if cap else n+1
  if i==0:v=-S(nb,nw,nk,not s,nd,-b,-a,y+1,nn)
  else:
   r=1 if d>=3 and not cap and i>2 else 0;v=-S(nb,nw,nk,not s,nd-r,-a-1,-a,y+1,nn)
   if v>a and(r or v<b):v=-S(nb,nw,nk,not s,nd,-b,-a,y+1,nn)
  if v>bt:bt,bm=v,p
  a=max(a,v)
  if a>=b:
   if not cap:h=s<<10|p[0]<<5|p[-1];H[h]=H.get(h,0)+d*d+1
   break
 if d>0:TT[key]=(d,bt,0 if a0<bt<b else 1 if bt>=b else 2,bm)
 return bt
def choose(B,W,K,s,n,lg):
 global N,L,TT,H;ms=[m for m in gen(B,W,K,s)if''.join(map(nm,m[0]))in set(lg)]
 if not ms:return lg[0]
 if len(ms)==1:return''.join(map(nm,ms[0][0]))
 pc=(B|W).bit_count();L=(10,13,18,26)[(pc<=20)+(pc<=14)+(pc<=8)]*1000;TT={};H={};N=0;bt=ms[0];q={}
 for d in range(4,20):
  try:
   a=-INF;cur={}
   for i,(p,nb,nw,nk,sc)in enumerate(sorted(ms,key=lambda m:q.get(m[0],m[4]),reverse=True)):
    nn=0 if abs(R[p[0]]-R[p[1]])==2 else n+1;v=-S(nb,nw,nk,not s,d-1,-INF,INF,1,nn)if i==0 else-S(nb,nw,nk,not s,d-1,-a-1,-a,1,nn)
    if i and v>a:v=-S(nb,nw,nk,not s,d-1,-INF,-a,1,nn)
    cur[p]=v
    if v>a:a,bt=v,(p,nb,nw,nk,sc)
   q=cur
   if a>MATE-1000 or N>L*2//3:break
  except ValueError:break
 return''.join(map(nm,bt[0]))
URL=os.getenv('MAKEFUN_ENV_URL','').rstrip('/')
def post(p,d):return json.loads(U.urlopen(U.Request(URL+p,json.dumps(d).encode(),{'Content-Type':'application/json'})).read())
def main():
 st=post('/game',{})
 while st.get('status')!='done':
  lg=st.get('legal_moves')
  if lg:B,W,K,s,n=parse(st['position']);st=post('/move',{'game':st.get('game'),'move':choose(B,W,K,s,n,lg)})
  else:st=post('/game',{})
  if'position'not in st:st=post('/game',{})
if __name__=='__main__':main()