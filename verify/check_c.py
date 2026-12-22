#!/usr/bin/env python3
"""Checks the numerical parts of Lemmas 3, 5, 6 and the construction G_n, in exact arithmetic.
1) Aut(G_n) by backtracking, and tau~(G_n) = |S|*tau(H) (exact determinant) = (n-3)*a_{n-4}, for 6<=n<=14.
2) (n-3)*a_{n-4} > (n-3)^{n-4}, and every bound (f,r) in Lemma 3 is <= (n-3)^{n-4}, for 7<=n<=300.
3) The ratio in Theorem C. Standard library only."""
from fractions import Fraction
def det(M):
    M=[[Fraction(x) for x in r] for r in M];n=len(M);d=Fraction(1)
    for c in range(n):
        p=next((r for r in range(c,n) if M[r][c]!=0),None)
        if p is None: return 0
        if p!=c: M[p],M[c]=M[c],M[p];d=-d
        d*=M[c][c]
        for r in range(c+1,n):
            k=M[r][c]/M[c][c]
            if k:
                for j in range(c,n): M[r][j]-=k*M[c][j]
    assert d.denominator==1
    return d.numerator
def tau(adj,vs):
    vs=list(vs);return det([[len(adj[a]&set(vs)) if a==b else -(b in adj[a]) for b in vs[1:]] for a in vs[1:]])
def auts(adj,n):
    out=[]
    def rec(im):
        k=len(im)
        if k==n: out.append(tuple(im));return
        for c in range(n):
            if c not in im and len(adj[c])==len(adj[k]) and all((j in adj[k])==(im[j] in adj[c]) for j in range(k)): rec(im+[c])
    rec([]);return out
def a(x):
    p,q=1,x
    for _ in range(x-1): p,q=q,x*q-p
    return q
for n in range(6,15):
    co={(i,i+1) for i in range(n-4)}|{(0,n-3),(0,n-2)}      # p_i=0..n-4, u=n-3, v=n-2, z=n-1
    adj=[{j for j in range(n) if j!=i and (i,j) not in co and (j,i) not in co} for i in range(n)]
    A=auts(adj,n);swap=tuple(n-2 if i==n-3 else n-3 if i==n-2 else i for i in range(n))
    assert sorted(A)==sorted([tuple(range(n)),swap])
    S=adj[n-3]-{n-2};assert S==adj[n-2]-{n-3} and len(S)==n-3
    assert len(S)*tau(adj,[i for i in range(n) if i not in (n-3,n-2)])==(n-3)*a(n-4)
print("construction G_n verified for 6<=n<=14")
for n in range(7,301):
    U=(n-3)**(n-4);assert (n-3)*a(n-4)>U
    for f in range(0,n-2):
        for r in range(1,(n-f)//2+1):
            if f: assert f**(f-1)*n**(r-1)<=U
            elif n%2==0: assert n**(r-1)<=U
print("inequalities verified for 7<=n<=300")
for n in (10,100,1000): print("n=%d  (n-3)a_{n-4}/(n-2)^{n-3} = %.6f"%(n,Fraction((n-3)*a(n-4),(n-2)**(n-3))),"(e^-2=0.135335)")
