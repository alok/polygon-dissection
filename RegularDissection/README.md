# Congruent dissections of regular polygons in Lean

[Theorem statements](../RegularPolygon/Positive.lean) · [Definition of `CanDivide`](../RegularPolygon/Similarity.lean) · [Examples and checks](Checks.lean)

Each part is an isometric image of a single finite union of closed convex polygons with nonempty interior. One isometry moves the entire part. Reflections and disconnected parts are allowed. The images cover the regular polygon exactly and their interiors are pairwise disjoint.

## Sufficient conditions

Here $n$ counts sides and $k$ counts parts. Assume $n \ge 3$ and $k \ge 2$ unless indicated. Each theorem below is in the namespace `RegularPolygon` and concludes `CanDivide (polygon n) k` for the indicated values.

| Theorem | Hypotheses | Lean proof | Related results and construction credits |
| --- | --- | --- | --- |
| `divides_four_sides` | $k \mid 4n$ | [DividesFourSides](DividesFourSides.lean) | [wan0201 and 4454aa, general case](#divisors-of-four-times-the-side-count) |
| `sides_divide_twice` | $n \mid 2k$ | [SidesDivideTwice](SidesDivideTwice.lean) | [Kuyanov, Guzenko, Libra and others, by case](#when-the-side-count-divides-twice-the-part-count) |
| `six_ten` | $(n,k)=(6t,10t)$ for a positive integer $t$ | [SixTen](SixTen.lean) | [Libra, full family. Both constructions draw on 4454aa](#a-regular-6t-gon-in-10t-parts) |
| `six_sixteen` | $(n,k)=(6t,16t)$ for a positive integer $t$ | [SixSixteen](SixSixteen.lean) | [Methods of 4454aa and kermanx. Libra for large $t$](#a-regular-6t-gon-in-16t-parts) |
| `square_all` | $n=4$ and any $k \ge 1$ | [SquareAll](SquareAll.lean) | [Elementary strip construction](#squares-and-regular-hexagons) |
| `hex_known` | $n=6$ and $k$ is a multiple of 2, 3 or a square greater than 1, or $k$ is 5 or 7 | [HexSquareFactor](HexSquareFactor.lean) | [Kuyanov, Clarke and Libra, by case](#squares-and-regular-hexagons) |

For example, the first theorem gives a dodecagon in 16 parts and the second gives a pentagon in 30 parts. These are existence results. They do not specify the number of connected components in a gallery drawing.

Two [corollaries](../RegularPolygon/Positive.lean) combine these results and inherit [their construction credits](#construction-credits).

- `thirds_to_three` assumes $n \mid 3k$, $k \le 3n$ and $3k \ne 7n$. It also requires even $n$ when $3k=5n$ or $3k=8n$.
- `sixths_of_eight` assumes even $n$, $n \mid 6k$ and $k \mid 8n$.

## Build and check

Run these commands from the repository root with the [pinned Lean version](../lean-toolchain) and [Mathlib revision](../lake-manifest.json).

```sh
lake exe cache get
lake build RegularPolygon.Positive
lake env lean -DwarningAsError=true RegularDissection/Checks.lean
```

Use `import RegularPolygon.Positive` to load the proofs. The original `RegularPolygon` import still loads the three-part and four-part results.

[Checks.lean](Checks.lean) verifies that the two dissection predicates agree by definition, applies the theorems to $(18,30)$, $(30,80)$, $(4,29)$ and $(6,25)$, and prints the axioms of 17 declarations. The [recorded output](axioms.txt) lists only `propext`, `Classical.choice` and `Quot.sound`. The check file was called `Review27Audit.lean` in that run. The [SHA-256 list](sources.sha256) covers the 355 Lean sources in the build of `RegularPolygon.Positive`, including the shared modules already in this repository.

The six external checkers and Comparator were run on an earlier export of the two divisibility theorems only. The combined library above was checked with Lean.

## Construction credits

These notes separate earlier results, ideas used in this project and the particular proofs checked by Lean. The date of a formalization does not establish priority. The links to other authors’ arguments are references. Lean checks the proofs in this repository.

### Divisors of four times the side count

**wan0201 and 4454aa** both reported that a regular $ab$-gon admits $4a$ congruent parts. See [wan0201’s post 5](https://chaoli.club/index.php/12478/0#p104878) and [manuscript](https://chaoli.club/index.php/attachment/6b2cc2af70937_RegularPolygon-4n.pdf/download), and [4454aa’s proof](https://github.com/4454aa/even-sided-regular-polygons-in-eight/blob/58164fb0e1e9445e7ec496ec8349800b1ea84c4a/proof/proof.tex). Together with the elementary case $k \mid 2n$, this gives the full range $k \mid 4n$. Indeed, if $k \mid 4n$ but $k \nmid 2n$, then $k=4a$ with $a \mid n$.

The matching approach extends [Qian Tang’s four-part theorem](../RegularPolygon/Four.lean). The present [Lean proof](DividesFourSides.lean) reduces the boundary step to [exact coverage of an outer ring](FromCollar.lean). The [sources for the matching method](../gallery/SOURCES.md#methods-and-the-table) include Laczkovich, Grabowski, Máthé, Pikhurko, Tutte, Cui and Kano. For the example $(12,16)$, see also [kermanx’s coordinates](https://github.com/kermanx/regular-polygon-dissections/blob/b5f1b1c66081ce1ae2e5576de67c051e032a8951/certificates/Dodecagon.json) and [Analysis’s drawings in post 9](https://chaoli.club/index.php/12478/0#p104923).

### When the side count divides twice the part count

- **Even polygons.** [Fedor Kuyanov](../gallery/SOURCES.md#fedor-kuyanov) gave the family $k=mn/2$. The [Lean argument](Even.lean) uses [Kuyanov’s pairing of opposite strips](../gallery/SOURCES.md#analysis-and-4454aa), [taken in reverse order](PairRows.lean). For rhombic rosettes see [Alan H. Schoen](https://www.schoengeometry.com/b-fintil-media/7-16rosettes.pdf). For specific ratios see [Analysis and 4454aa](../gallery/SOURCES.md#analysis-and-4454aa).
- **Odd polygons with at least five sides.** [Kuyanov’s glide reflection](../gallery/SOURCES.md#fedor-kuyanov) gives $k=mn$ for odd $m$ with $3 \le m < \cot^2(\pi/(2n))$. [The Lean proof](SidesDivideTwice.lean) uses [a different construction](WideSector.lean) for every integer multiplier $m \ge 2$, including even multipliers. The case $m=1$ follows by cutting from the center to the vertices. Its conclusion allows disconnected parts.
- **Equilateral triangles.** [Pavel Guzenko’s 15- and 30-part constructions](https://kvantik.com/issue/pdf/2020-08.pdf#page=30) include the 15-part example studied here when choosing the motions. [Amit Bendkhale’s question](https://math.stackexchange.com/questions/3629005) mentions multiples of three. **Libra (yingqi-z20)** gives a general construction for all $3m$ parts in the [odd case](https://github.com/yingqi-z20/congruent-polygon-dissections/blob/6268c958b1847d7534e9d963d622cc59166c8469/triangle_more/result/证明.md) and the [extension to all multipliers](https://github.com/yingqi-z20/congruent-polygon-dissections/blob/6268c958b1847d7534e9d963d622cc59166c8469/triangle_more/result/double/证明.md). Our [Lean proof](TriangleMultiple.lean) uses a pair of triangular arrays for all multipliers greater than one.

### A regular 6t-gon in 10t parts

**[Libra (yingqi-z20)](https://github.com/yingqi-z20/congruent-polygon-dissections/blob/6268c958b1847d7534e9d963d622cc59166c8469/octagon/sector/README.md) gives the full family for every positive integer $t$**, with 270 closed triangles per part. The triangular arrays in both Libra’s construction and the proof formalized here draw on [4454aa’s three-cell construction](https://github.com/4454aa/even-sided-regular-polygons-in-eight/blob/58164fb0e1e9445e7ec496ec8349800b1ea84c4a/proof/sector3.md). That work treats different counts, namely $3n$ for even $n$ and $3n/2$ when $4 \mid n$.

Libra uses two triangular arrays of side lengths 14 and 15. [Our Lean proof](SixTen.lean) uses [arrays of side lengths 19 and 20](RadialTables.lean) and [five-point paths with alternating horizontal and vertical steps](RadialRoute.lean). The [seven-component gallery drawings](../gallery/SOURCES.md#seven-components-and-triangular-inlays) use a further construction drawing on 4454aa and kermanx. The theorem `six_ten` asserts existence and gives no component count.

### A regular 6t-gon in 16t parts

The construction behind [`six_sixteen`](SixSixteen.lean) draws on [4454aa’s two triangular arrays](https://github.com/4454aa/even-sided-regular-polygons-in-eight/blob/58164fb0e1e9445e7ec496ec8349800b1ea84c4a/proof/sector3.md) and the use of symmetries and a translation in [kermanx’s dodecagon in 16 parts](https://github.com/kermanx/regular-polygon-dissections/blob/b5f1b1c66081ce1ae2e5576de67c051e032a8951/certificates/Dodecagon.json). The latter is $(12,16)$, whereas this family gives $(12,32)$ at $t=2$. The proof uses [its own four-point tables](StarData.lean).

For both families with $n=6t$, [Libra’s fixed-ratio theorem](https://github.com/yingqi-z20/congruent-polygon-dissections/blob/6268c958b1847d7534e9d963d622cc59166c8469/families/任意有理比例的素数幂.md) also gives constructions using just rotations and translations for **all sufficiently large** $t$. The two Lean theorems here cover **every** positive $t$ and allow reflections.

### Squares and regular hexagons

- **Squares.** [Equal parallel strips](SquareAll.lean) give the elementary construction for every $k \ge 1$. See also [Bendkhale’s description](https://math.stackexchange.com/questions/3629005).
- **Hexagons.** Fedor Kuyanov published the constructions for even counts and for five and seven parts in [*Kvantik*, May 2025, pp. 8–9, figures 5–7](https://kvantik.com/issue/pdf/2025-05.pdf#page=11). See [Kuyanov’s solver](https://github.com/kuyanov/mathpuz-solver/tree/main/shape-dividing). [HexFiveSeven](HexFiveSeven.lean) checks coordinate lists generated by this project. Multiples of three also follow from the even-polygon construction above.
- **Hexagons with a square factor in the part count.** [Libra (yingqi-z20)](https://github.com/yingqi-z20/congruent-polygon-dissections/blob/6268c958b1847d7534e9d963d622cc59166c8469/hexagon/squares.zh.md) gives the whole family $k=ts^2$ for integers $t \ge 1$ and $s \ge 2$, with each part a concave hexagon with connected interior. The Lean statement here only asserts existence. Our [annulus proof](HookRing.lean) and [subdivision](HexSquareFactor.lean) use **Andrew Clarke’s hook tilings**, described in [Matthias Weber, *Games, Graphs, and Groups*, Proposition 2.2.10 and Example 2.2.2](https://scholarworks.iu.edu/iuswrrest/api/core/bitstreams/90973f1a-e66f-4a94-9b1a-02bf140c13fc/content#page=65).

### Corollaries

[`thirds_to_three` and `sixths_of_eight`](../RegularPolygon/Positive.lean) combine the preceding results by arithmetic. Their cases inherit the credits above. For the sources of specific illustrations, see the [gallery credits](../gallery/SOURCES.md).
