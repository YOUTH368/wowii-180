# SPDX-License-Identifier: MIT
import gzip
from collections import deque
from collections import Counter
def inspect(G):
 n=len(G)
 masks=[sum(1<<j for j in G[i]) for i in range(n)]
 allv=(1<<n)-1
 def flood(sub):
  if not sub: return 0
  seen=sub&-sub; q=seen
  while q:
   v=q&-q;q-=v
   more=masks[v.bit_length()-1]&sub&~seen
   seen|=more;q|=more
  return seen
 def independent(s):
  while s:
   v=s&-s;s-=v
   if masks[v.bit_length()-1]&s:return False
  return True
 def bipartite(s):
  unseen=s;color=0
  while unseen:
   v=unseen&-unseen;unseen-=v
   queue=[(v,0)]
   for u,c in queue:
    N=masks[u.bit_length()-1]&s
    if (N&~unseen)&(color if c else ~color):return False
    q=N&unseen;unseen^=q
    if c==0:color|=q
    while q:
     v=q&-q;q-=v;queue.append((v,1-c))
  return True
 if flood(allv)!=allv: return None
 def even(v):
  d=[-1]*n; d[v]=0; Q=deque([v])
  while Q:
   u=Q.popleft()
   for w in G[u]:
    if d[w]<0:d[w]=d[u]+1;Q.append(w)
  return sum(x%2==0 for x in d)
 E=max(even(v) for v in range(n))
 subsets=sorted(range(1,allv+1),key=int.bit_count)
 a=next(x.bit_count() for x in reversed(subsets) if independent(x))
 b=next(x.bit_count() for x in reversed(subsets) if bipartite(x))
 for s in subsets:
  if flood(s)!=s:continue
  N=s
  q=s
  while q:
   v=q&-q; q-=v
   N|=masks[v.bit_length()-1]
  if N==allv:
   L=2 if n==2 else n-s.bit_count()
   return (L+b-a-E-1, a, b, L, E)
def atlas():
 for block in gzip.open("atlas.dat.gz","rt").read().split("GRAPH ")[1:]:
  _,order,*edges=block.splitlines()
  adj=[set() for _ in range(int(order.split()[1]))]
  for edge in edges:
   u,v=map(int,edge.split());adj[u].add(v);adj[v].add(u)
  yield adj
if __name__=='__main__':
 C=Counter()
 for G in atlas():
  if len(G)<2:continue
  values=inspect(G)
  if values is None:continue
  C[len(G),values[0]]+=1
  if values[0]<0:print("COUNTEREXAMPLE",G,values);break
 else:
  for n in range(2,8):print(n,sum(v for (k,s),v in C.items() if k==n),C[n,0],min(s for k,s in C if k==n))
