"""Regenerate example orders using the matching construction. Requires networkx."""
import itertools as it
import math, json
from pathlib import Path
import networkx as nx

def construct(m,d):
    D=2*d
    r=m//2
    def layer(i):
        return [sum(1<<x for x in c) for c in it.combinations(range(m),i)]
    def points(a):
        return [str(i+1) for i in range(m) if a>>i&1]
    if D>math.comb(m,r):
        rows=construct(m,d-1)
        seen={frozenset(s) for row in rows for s in [row[:r],row[-r:]]}
        a=next(x for x in layer(r) if frozenset(points(x)) not in seen)
        return rows+[''.join(points(a)+points(~a))]
    l=next(i for i in range(1,r+1) if math.comb(m,i)>=D)-1
    seeds=layer(l)+list(range(-1,-1-D+math.comb(m,l),-1))
    G=nx.Graph()
    for i in range(l,r):
        for a in seeds if i==l else layer(i):
            for b in layer(i+1):
                if a<0 or not a&~b: G.add_edge(('out',a),('in',b))
        for b in layer(i+1): G.add_edge(('in',b),('out',b))
    for a,b in it.combinations(layer(r),2):
        if not a&b: G.add_edge(('out',a),('out',b))
    mates={}
    for x,y in nx.max_weight_matching(G,maxcardinality=True):
        mates[x]=y
        mates[y]=x
    assert len(mates)==len(G)
    down={}
    for i in range(l):
        A=layer(i)
        links=nx.Graph([(a,b) for a in A for b in layer(i+1) if not a&~b])
        down.update(
                    {b:a for a,b in nx.bipartite.maximum_matching(links,top_nodes=A).items() if a in A})
    def prefix(a):
        if not a: return []
        b=down.get(a,a&(a-1))
        return prefix(b)+points(a^b)
    paths={}
    for a in seeds:
        p=prefix(max(0,a))
        for i in range(l,r):
            b=mates['out',a][1]
            p+=points(b^max(0,a))
            a=b
        paths[a]=p
    return [''.join(p+points(~(a|b))+paths[b][::-1]) for a,p in paths.items()
            for b in [mates['out',a][1]] if a<b]

if __name__=='__main__':
    rows={m:[construct(m,d) for d in range(1,(math.comb(m,m//2)+1)//2+1)] for m in range(2,10)}
    Path(__file__).with_name('orders.js').write_text('const orders = '+json.dumps(rows)+';\n')
