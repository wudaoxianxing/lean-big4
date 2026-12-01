# MacNeish's lower bound for mutually orthogonal Latin squares

This Lean 4 library formalizes the positive construction in Harris F. MacNeish,
“Euler Squares,” *Annals of Mathematics*, second series, 23(3), 221–227 (1922).
For every integer $n \ge 2$, it constructs a family of $B(n)$ mutually
orthogonal Latin squares of order $n$, where $v_p(n)$ is the exponent of $p$
in the prime factorization of $n$. [Original paper](https://doi.org/10.2307/1967920)

$$
B(n) = \min_{\substack{p\mid n \\ p\ \mathrm{prime}}} p^{v_p(n)} - 1.
$$

The formalization covers the lower bound $N(n) \ge B(n)$, where $N(n)$ is the
maximum family size. MacNeish also conjectured the upper bound $N(n) \le B(n)$.
Parker disproved that conjecture. The subsequent work of Bose, Shrikhande and
Parker gives, for example, $N(10) \ge 2$ although $B(10)=1$.
[Bose, Shrikhande and Parker (1960), pp. 189–190](https://doi.org/10.4153/CJM-1960-016-5)

## Modules and principal results

All declarations in the four mathematical modules belong to the `MacNeish` namespace.

| Module | Declarations and results |
| --- | --- |
| `LeanBig4.MacNeish.Defs` | `LatinSquare` requires a bijection in every row and column. `Orthogonal` requires a bijection from cells to ordered symbol pairs. `MutuallyOrthogonal` applies this to every pair of distinct indices. |
| `LeanBig4.MacNeish.FiniteField` | `affineSquare` has entry $ar+c$ for a nonzero field element $a$. `exists_mols_prime_power` gives $p^r-1$ squares of order $p^r$ for prime $p$ and $r\ge1$. `exists_three_mols_order_four` gives three of order 4. |
| `LeanBig4.MacNeish.Product` | `mutuallyOrthogonal_pi` preserves orthogonality under coordinatewise products. `exists_mols_fin_product` combines families of a common size into a family of that size at the product order. |
| `LeanBig4.MacNeish.LowerBound` | `lowerBoundSize` computes the bound. `macneish_lower_bound` proves existence for all $n\ge2$. `exists_three_mols_order_twenty` gives three squares since $20=4\cdot5$. |

Use `import LeanBig4` to load the library. Its entry point also imports
`LeanBig4.Basic`, the Lake template module. The standalone `SmokeTest.lean`
checks that Mathlib imports and that Lean proves $1+1=2$.

## Reproduce the build

The `lean-toolchain` file selects Lean **4.36.0**. The Lake manifest pins
Mathlib **v4.36.0** at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
[Pinned Mathlib source](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842)

With Git and elan installed, run `lake exe cache get` from the repository root
on a fresh checkout to fetch the pinned Mathlib build cache. The following
command rebuilds all local modules using that cache, then runs the smoke test
(POSIX shell or PowerShell 7).

```sh
lake clean LeanBig4 && lake build && lake env lean SmokeTest.lean
```

Run the following check from the same directory after building. Lean exits
successfully when each theorem reports exactly the three foundational
dependencies shown below. A changed diagnostic makes `#guard_msgs` fail.

```sh
echo "import LeanBig4
/-- info: 'MacNeish.macneish_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MacNeish.macneish_lower_bound
/-- info: 'MacNeish.exists_three_mols_order_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MacNeish.exists_three_mols_order_four
/-- info: 'MacNeish.exists_three_mols_order_twenty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MacNeish.exists_three_mols_order_twenty" | lake env lean --stdin
```

## License

[Apache License 2.0](LICENSE)

# Moore's losing positions in generalized Nim

This Lean 4 library also formalizes the normal-play criterion in E. H. Moore,
“A Generalization of the Game Called Nim,” *Annals of Mathematics*, second
series, 11(3), 93–94 (1910). A move strictly reduces between one and $k$ heaps,
leaving all other heaps unchanged. The player with no legal move loses.
[Original paper](https://www.jstor.org/stable/1967321)

For every $k \ge 1$ and every finite position, including the empty position,
`MooreNim.moore_nim_losing_iff` proves that the position is losing if and only
if the number of ones in **each** binary column is divisible by $k+1$.

## Modules and principal results

The five files in `LeanBig4/MooreNim/` contain 391 lines, including comments
and blank lines. Use `import LeanBig4` to load all five modules.

| Module | Declarations and results |
| --- | --- |
| `LeanBig4.MooreNim.Defs` | `ValidMove` strictly decreases `totalStones`, giving a well-founded definition of `Losing`. `Winning` means that some legal move reaches a losing position. `IsBalanced` tests divisibility of every `columnCount`. |
| `LeanBig4.MooreNim.EasyDirection` | `not_isBalanced_of_validMove` shows that a move from a balanced position removes between one and $k$ ones from the highest changed column. |
| `LeanBig4.MooreNim.HardDirection` | `exists_validMove_isBalanced_of_not_isBalanced` constructs a legal move to a balanced position by balancing the high bits first and then choosing the low bits. |
| `LeanBig4.MooreNim.Theorem` | `moore_nim_losing_iff` combines both directions by induction on the total number of stones. |
| `LeanBig4.MooreNim.Examples` | For $k=1$, $(1,2,3)$ loses and $(1,2,2)$ wins. For $k=2$, $(1,2,3,3)$ loses and $(1,2,3)$ wins. All four outcomes follow from the main theorem. |

## Reproduce the build

The build command above clears this project's build outputs and uses the pinned
Mathlib cache. The clean build and the standalone smoke test both finished with
zero errors and zero warnings. The project's Lean sources contain zero `sorry`
placeholders. After `import LeanBig4`, `#print axioms` reported exactly
`propext`, `Classical.choice`, and `Quot.sound` for each of these declarations.

```lean
import LeanBig4

#print axioms MooreNim.moore_nim_losing_iff
#print axioms MooreNim.nim_123_losing
#print axioms MooreNim.nim_122_winning
#print axioms MooreNim.moore_1233_losing
#print axioms MooreNim.moore_123_winning
```
