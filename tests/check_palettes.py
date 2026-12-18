#!/usr/bin/env python3
"""Exact finite checks for the perimeter model; not a proof of its volume."""
from itertools import combinations, combinations_with_replacement
from math import comb, prod


def admissible(A, B, Q):
    return sum(B) <= 2 * Q and all(B[i] <= sum(A[j] for j in range(3) if j != i)
                                    for i in range(3))


def interval_audit():
    rows = 0
    high = 0
    for Q in range(1, 13):
        t = Q // 3
        intervals = [(a, b) for a in range(Q+1) for b in range(a, Q+1)]
        for triple in combinations_with_replacement(intervals, 3):
            A, B = zip(*triple)
            corners = all(sum(x) <= 2*Q and 2*max(x) <= sum(x)
                          for x in __import__('itertools').product(*triple))
            accept = admissible(A, B, Q)
            assert corners == accept
            rows += 1
            if not accept:
                continue
            w = sorted(b-a for a, b in triple)
            assert sum(w) <= Q
            assert 27 * prod(w) <= Q**3
            if sum(w) == Q:
                assert all(a+b == Q for a, b in triple)
            if w[-2] > t:
                assert t - w[0] >= w[-1] - t
                high += 1
    return rows, high


def graph_audit():
    total = 0
    for n in range(1, 7):
        edges = list(combinations(range(n), 2))
        ix = {e:i for i,e in enumerate(edges)}
        triangles = [sum(1 << ix[e] for e in combinations(t,2))
                     for t in combinations(range(n),3)]
        for mask in range(1 << len(edges)):
            if any(mask & m == m for m in triangles):
                continue
            N = [0]*n
            for i, (u,v) in enumerate(edges):
                if mask >> i & 1:
                    N[u] |= 1 << v
                    N[v] |= 1 << u
            common = sum(1 for u,v in edges if N[u] & N[v])
            assert common >= mask.bit_count()-n//2
            total += 1
    return total


def dilation_audit():
    # Order pairs so a triangle's final edge can test all earlier lengths.
    results = {}
    for Q in range(1, 4):
        for n in range(2, 6):
            edges = list(combinations(range(n), 2))
            ix = {e:i for i,e in enumerate(edges)}
            constraints = [[] for _ in edges]
            for t in combinations(range(n),3):
                i,j,k = sorted(ix[e] for e in combinations(t,2))
                constraints[k].append((i,j))
            d = []
            def search(k):
                if k == len(edges):
                    return 1
                lo, hi = 0,Q
                for i,j in constraints[k]:
                    a,b = d[i],d[j]
                    lo=max(lo,abs(a-b))
                    hi=min(hi,a+b,2*Q-a-b)
                ans=0
                for x in range(lo,hi+1):
                    d.append(x)
                    ans += search(k+1)
                    d.pop()
                return ans
            count = search(0)
            assert count >= (Q//3+1)**comb(n,2)
            if Q==1:
                assert count == 2**(n-1)
            results[Q,n]=count
    return results


def main():
    intervals, high = interval_audit()
    graphs = graph_audit()
    counts = dilation_audit()
    print(f'{intervals:,} interval triples ({high:,} feasible two-high triples); '
          f'{graphs:,} triangle-free graphs.')
    print('Exact dilation counts, n=5:', [counts[Q,5] for Q in range(1,4)])


if __name__ == '__main__':
    main()
