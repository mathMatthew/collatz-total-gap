# Occupation tail estimate

This note gives the occupation estimate used in the tail bound. Its endpoint-product and harmonic-sum comparisons are explained in [the occupation argument](entropy_occupation.md). The application to a finite union of cycles is described in the paper.

## 2. An explicit, weaker occupation estimate

For every finite segment P of distinct positive Collatz states and integer
X>=2, we have

    #{n in P: n<=X} <= 16*X^(20/21).                  (1)

The empty segment is immediate. Otherwise let m=min P,
L=floor(log_2 X)+1, and N=#{n in P:n<=m+X}. These selected states are
the N smallest states of P, and N<=X+1<=2^L. Drop the at most L selected
sources whose L-step endpoints fall outside P. Let n be the number kept.
The kept parity words are distinct: their sources differ by at most X<2^L.

The endpoint-product and harmonic-sum comparisons in the dependency give,
when n>0, the following lower bound on their mean odd count k:

    mean k >= alpha*L - [L^2*log 2 + L*H_n/3]/(n*log 3),
    alpha=log 2/log 3.

If N>=4L^2, then n>=3L^2 and H_n<=1+L*log 2. Consequently the
subtracted term is at most (4*log 2+1)/(9*log 3)<1. Also
alpha>63/100, since 3^63<2^100. Thus mean k>=(63/100)*L-1.

Set t=17/10 and a=20/21. The arithmetic-geometric mean inequality and
the sum over all binary words give

    n*t^(mean k) <= sum_(kept words) t^k <= (1+t)^L,
    n <= t*((1+t)/t^(63/100))^L <= t*2^(aL).         (2)

The last base comparison is the exact integer inequality

    27^2100 < 2^2000 * 10^777 * 17^1323.

For every integer L>=1, L^2<=2*2^(aL). Check L=1,2,3,4 by
L^42<=2^(21+20L). Thereafter L^2/2^(aL) decreases, since its ratio
is at most (25/16)/2^a<1. The latter inequality follows from
25^21<2^20*16^21.

If N<4L^2, this gives N<8*2^(aL). Otherwise, adding the at most L
omitted sources to (2) gives N<8*2^(aL) as well, since
L<=2*2^(aL) and t+2<8. Finally 2^L<=2X gives N<=16*X^a.
All states at most X are among those at most m+X, proving (1).

This proof applies to distinct segments. Counting each value of a repeated
cycle only once would not prove the same bound for its time-indexed visits.

## 3. A uniform tail estimate

For integer B>=2 and any such P, split its states at least B into the
shells [2^j B,2^(j+1)B), j>=0. By (1),

    sum_(n in P, n>=B) 1/n
      <= 32*B^(-1/21)*sum_(j>=0) 2^(-j/21)
      <= 1024*B^(-1/21).                             (3)

The last inequality uses 2^(-1/21)<31/32, which follows from
32^21<2*31^21. Only finitely many shells contain states, so comparison
with the infinite geometric series poses no interchange issue.

For a path whose distinct input states all exceed B, log(1+x)<=x and
(3) give

    log(product w) <= (1024/3)*B^(-1/21) = epsilon(B). (4)

This is a bound on all such finite prefixes, including arbitrarily long
prefixes. It assumes no convergence or no-cycle statement. Distinctness is
an explicit hypothesis.
