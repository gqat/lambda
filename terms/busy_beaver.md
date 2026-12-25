# Busy beaver

How much can a term of size `n` say? The code is in [busy_beaver.ml](busy_beaver.ml).

```math
\mathrm{BB}\lambda(n) = \max\,\{\, |\mathrm{nf}(M)| \;:\; M \text{ closed},\; |M| = n,\; M \text{ has a normal form} \,\}
```

The size is the number of bits in John Tromp's binary λ-calculus, and the maximum is 0 when there is no such term.

```math
|\lambda.\, M| = 2 + |M| \qquad |M\; N| = 2 + |M| + |N| \qquad |n| = n + 2
```

## Boring, and then not

```text
n     ...  19  20  21  22  23  24  25  26  27  28   29   30   31   32    33      34
BBλ   ...  19  20  22  24  26  30  42  52  44  58  223  160  267  298  1812  327686
```

For a while the best thing to do is nothing, the largest normal form is a term that is already normal. At 21 it starts to pay off to compute. The next one after the table is 38127987424941, and the one after that has 78 digits.

The program finds the values up to 25 by trying every closed term. The table is from [A333479](https://oeis.org/A333479).

## Why there is no program for it

Suppose that a computable `g` has `g(n) ≥ BBλ(n)` for every `n`. It can be taken to be monotone, just use the maximum of the values so far.

```text
1. g is computable, so a closed term G takes n in binary
   to the Church numeral of g(n) + 1
2. M(n) = G n has size c + O(log n)
3. for n large enough, m = |M(n)| ≤ n
4. |nf(M(n))| > g(n) ≥ g(m) ≥ BBλ(m)      a numeral k has size 5k + 6
5. |nf(M(n))| ≤ BBλ(m)                    M(n) is closed and has size m
```

So each value is a theorem of its own. The search here gives up when a term takes too many steps or grows too much, so alone it only gives a lower bound. It prints how many terms that was, and the upper bound is from Tromp.

## References

- T. Radó, *On non-computable functions*, 1962.
- J. Tromp, *Binary Lambda Calculus and Combinatory Logic*, 2008.
