# Finite rational coverage for the twenty-one-term bound

## Original statement

The sampling rules yield 728 distinct intervals. Exactly the eight listed reduced pairs escape coverage among the 5262 tested pairs.

## Source or original work

Hei Chun Leung and Chi Hoi Yip, Avoiding short progressions in Euclidean Ramsey theory II, first arXiv edition.

## Definitions and assumptions

Dimensions, lengths, coefficients and range restrictions are quantified explicitly in the proposition.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Avoiding short progressions in Euclidean Ramsey theory II

https://arxiv.org/pdf/2611.12360v1

File SHA-256: e132d466194de66f21b5642b1f19cb9f973e17471f07397ac90f4e40caab0e90

Section 4.2, page 9

There are exactly $5262$ pairs of coprime positive integers $(a,b)$ with $175a+11b<5775$. The computation described in Section 4 produces $728$ further intervals on which $G_{p,21}(U)\leq s$. Applying the exact criterion ( 13 ) to these intervals handles $5254$ of the $5262$ pairs, leaving the eight values $\left\{\frac{1}{4},\frac{1}{8},\frac{1}{9},\frac{1}{10},\frac{2}{11},\frac{2}{15},\frac{2}{23},\frac{3}{4}\right\}.$
For each integer $9\leq p\leq 65$, set $s=\lfloor(p-1)/4\rfloor$ and evaluate $G_{p,21}(j/10)$ for $0\leq j<5p$. By ( 9 ), these values of $u$ represent all multiples of $1/10$ modulo $p/2$. For each $u=j/10$ with $g=G_{p,21}(u)\leq s$, the Lipschitz estimate gives $G_{p,21}(U)\leq s$ whenever $U\in\left[u-\frac{s-g}{100},\,u+\frac{s-g}{100}\right]\pmod{p/2}.$ The computation yields $728$ distinct intervals, each associated with a specified choice of $p$ and $s$ and interpreted modulo $p/2$. There are $5262$ pairs of coprime positive integers satisfying $175a+11b<5775$. For each pair and each interval $[c,d]$, we apply ( 13 ) with $[A,B]=[s,p/2-s]$ and $T=p/2$. For exactly $5254$ pairs, at least one test holds, leaving the eight fractions in ( 25 ). The four additional cases in Subsection 3.3 are verified using ( 11 ). The files verify_uniform22_with_rational17.cpp, verify_gaps.cpp, verify_coverage.py, and verify_four.cpp, together with the two exact gap tables and instructions for reproducing the computations, are available at [ 12 ].
