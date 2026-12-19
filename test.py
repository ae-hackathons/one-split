import json,math
from pathlib import Path
data=json.loads(Path(__file__).with_name('orders.js').read_text().split(' = ')[1].strip()[:-1])
for m in range(2,10):
    sets=data[str(m)]
    assert len(sets)==(math.comb(m,m//2)+1)//2
    for d,rows in enumerate(sets,1):
        assert len(rows)==d
        assert all(sorted(r)==list('123456789'[:m]) for r in rows)
        cuts={frozenset(r[:i] if '1' in r[:i] else r[i:]) for i in range(1,m) for r in rows}
        assert len(cuts)*2==sum(min(2*d,math.comb(m,i)) for i in range(1,m))
    print(f'{m} examples, all {len(sets)} feature budgets through saturation passed.')
print('8 examples, 5 columns, 33 partitions', *data['8'][4])
