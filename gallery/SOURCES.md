# Sources of the dissections

A pair $(n,k)$ means a regular $n$-gon divided into $k$ congruent parts. The source of the construction and the source of a particular set of coordinates can differ. Here “project” means Qian Tang’s computer-assisted work in this repository. The links below identify the contributions we could trace. Repository dates record releases and do not establish priority.

[Gallery](README.md) · [Earlier drawings](#earlier-drawings) · [Methods and the table](#methods-and-the-table)

## Fedor Kuyanov

**Odd polygons.** The construction is credited to **Fedor Kuyanov**. See his [Christmas post](https://www.facebook.com/share/p/14yryF6RaSr/), his [pentagon](https://www.facebook.com/photo/?fbid=122205450044597369&set=pcb.122205450134597369) and [nonagon](https://www.facebook.com/photo/?fbid=122205450038597369&set=pcb.122205450134597369), and [the account on Chaoli, post 2](https://chaoli.club/index.php/12478/0#p104840). The latter credits Kuyanov with connected parts for odd $n$ and $k=nmt^2$, where $m$ is odd, $3\le m<\cot^2(\pi/(2n))$ and $t$ is a positive integer. The attribution of the square factor follows that account. The precise coordinates in this gallery were reconstructed or derived in the project.

| Examples | What is shown |
|---|---|
| (5,25), (7,35), (7,49), (9,45), (9,279) | Instances of Kuyanov’s construction. The drawings use a glide reflection inferred from his two diagrams. |
| (63,189) | Kuyanov’s threefold construction with the project’s choice of chords for the 21-sided outline. |
| (5,135), (7,189) | Kuyanov’s family with $m=3$ and $t=3$. These drawings extend the small tiles in rings. The illustrated ring arrangement is the project’s implementation. |
| (5,125) | The building block is **Kuyanov’s concave pentagon** from (5,15). The project enlarged the pattern and joined twelve of these small tiles into [one part](5-125/fold-detail.svg). The count 125 also follows from the elementary subdivision of each of five central triangles into 25 triangles. |
| (5,15) | **Kuyanov** gave a connected solution. The [four-component drawing](../pentagon-15/pentagon-15.svg) is a different solution from the project’s [three-layer construction](../triple-sides/README.md). |

**Even polygons.** [Chaoli, post 2](https://chaoli.club/index.php/12478/0#p104840) also credits Kuyanov with the even-sided family $k=mn/2$. For the geometry of rhombic rosettes see [Alan H. Schoen](https://www.schoengeometry.com/b-fintil-media/7-16rosettes.pdf). The following distinctions concern the shape and the grouping of the parts.

- **(8,40), (8,80).** These use an even-sided adaptation of Kuyanov’s strip construction. A symmetry of the strip allows translations. Cutting each strip in half gives the second drawing.
- **(6,10).** Kuyanov gave the even-part strip construction in [*Kvantik*, May 2025, pp. 8–9, figure 5](https://kvantik.com/issue/pdf/2025-05.pdf#page=11). The two drawings here vary the strip boundaries, one with two equal bands and one with central symmetry. Credit for the underlying method goes to Kuyanov.

## Alternating strips

**(10,25), (10,60).** These project drawings extend the idea of unequal arms in a hexagonal ring to four alternating steps in a decagon. See [Matthias Weber, *Games, Graphs, and Groups*, Proposition 2.2.10 and Figure 2.26](https://scholarworks.iu.edu/iuswrrest/api/core/bitstreams/90973f1a-e66f-4a94-9b1a-02bf140c13fc/content#page=65) for the hexagonal construction and [Alan H. Schoen](https://www.schoengeometry.com/b-fintil-media/7-16rosettes.pdf) for the rhombic rosettes. The precise steps are given for [25 parts](10-25/alternating.txt) and [60 parts](10-60/alternating.txt).

## Analysis and 4454aa

For a regular $2b$-gon divided into $3b$ parts, see [**Analysis** on Chaoli, post 9](https://chaoli.club/index.php/12478/0#p104923) for odd $b$, and [**4454aa** (爱吃鱼的小猪), post 8](https://chaoli.club/index.php/12478/0#p104922) for even $b$. The even-polygon result above also covers these counts.

- **(10,15), (14,21), triangle and hexagon.** Credit **Analysis** for this construction. Compare the [original figure](https://chaoli.club/index.php/attachment/6b3126b71bdd0_fig1_and_fig3.png) with the [decagon](10-15/two.svg) and [14-gon](14-21/two.svg). One triangle near the centre travels with a hexagon on the opposite side. The project worked out coordinates for the same pattern. The original image is linked here, and the two gallery images are drawn from the accompanying coordinates.
- **(8,12), (12,18), (16,24), (20,30), two triangles and a hexagon.** The starting construction is [4454aa’s three-cell sector method](https://github.com/4454aa/even-sided-regular-polygons-in-eight/blob/58164fb0e1e9445e7ec496ec8349800b1ea84c4a/proof/sector3.md). See also the [original octagon](https://github.com/4454aa/even-sided-regular-polygons-in-eight/blob/58164fb0e1e9445e7ec496ec8349800b1ea84c4a/octagon/octagon12.svg). This project used adjacent sectors to obtain a three-component outline with twelve corners.
- **(8,12), (12,18), (16,24), two bent strips.** These use [Kuyanov’s strip idea](#fedor-kuyanov). The project pairs parallel subdivisions of opposite strips in reverse order. This gives a second picture for the counts covered by 4454aa.
- **(10,30).** [4454aa’s construction](https://github.com/4454aa/even-sided-regular-polygons-in-eight/blob/58164fb0e1e9445e7ec496ec8349800b1ea84c4a/proof/sector3.md) gives $3n$ parts for even $n$. The [project’s version](../triple-sides/README.md) uses a triangle and a trapezoid.

## Seven components and triangular inlays

**(12,20), (18,30), (24,40).** The project obtained the seven-component pattern by allowing pieces to cross sector boundaries. The search used [4454aa’s sector coordinates](https://github.com/4454aa/even-sided-regular-polygons-in-eight/blob/58164fb0e1e9445e7ec496ec8349800b1ea84c4a/proof/sector3.py) and [kermanx’s method of propagating lines by the motions and their inverses](https://github.com/kermanx/regular-polygon-dissections/blob/b5f1b1c66081ce1ae2e5576de67c051e032a8951/tools/search.py#L123-L151). [Libra (yingqi-z20)](https://github.com/yingqi-z20/congruent-polygon-dissections/blob/6268c958b1847d7534e9d963d622cc59166c8469/PRIOR-ART.md) also gives a construction for the $6t$-gon in $10t$ parts.

**The inlay operation.** The idea of cutting off a corner and checking how the copies permute comes from [kermanx’s dodecagon construction](https://github.com/kermanx/regular-polygon-dissections/blob/b5f1b1c66081ce1ae2e5576de67c051e032a8951/tools/family.py). Here two triangles related by a half-turn move together. The underlying tilings have separate sources.

| Inlay | Underlying construction |
|---|---|
| (8,24) | [4454aa’s $3n$ family](https://github.com/4454aa/even-sided-regular-polygons-in-eight/blob/58164fb0e1e9445e7ec496ec8349800b1ea84c4a/proof/sector3.md), in the two-component form of [Triple sides](../triple-sides/README.md). |
| (10,15) | [Libra (yingqi-z20) gives this same symmetric quadrilateral and hexagon](https://github.com/yingqi-z20/congruent-polygon-dissections/blob/6268c958b1847d7534e9d963d622cc59166c8469/even6/sector/oddhalf.md) before the inlay. Libra credits [the project’s $3n$ construction](../triple-sides/README.md), based on 4454aa’s placements, and combines two mirror images of its tile. The separate triangle-and-hexagon picture above is credited to Analysis. |
| (12,18) | The three-component adaptation of [4454aa’s method](#analysis-and-4454aa). |
| (12,20), (18,30), (24,40) | The seven-component pattern above. |

## Elementary subdivisions

**(16,8).** The count follows from the elementary sector construction. Joining the centre to each vertex and each edge midpoint gives 32 congruent triangles. The seven drawings illustrate different ways of grouping four triangles into one part using rotations and reflections.

**Equilateral tiles.** In [these seven examples](../equilateral-tiles/) the counts follow from subdividing each central triangle into $t^2$ congruent triangles. The project replaced the two equal sides with matching broken lines to obtain edge-to-edge tilings by concave equilateral polygons. The examples are (7,28), (9,36), (10,90), (13,52), (15,60), (15,135) and (20,80). The claim here concerns the illustrated shapes.

## Earlier drawings

- **(10,8).** Earlier drawings include [kermanx’s decagon](https://github.com/kermanx/regular-polygon-dissections/blob/b5f1b1c66081ce1ae2e5576de67c051e032a8951/certificates/Decagon.json), [wan0201’s post 5](https://chaoli.club/index.php/12478/0#p104878) and [4454aa’s decagon](https://github.com/4454aa/even-sided-regular-polygons-in-eight/blob/58164fb0e1e9445e7ec496ec8349800b1ea84c4a/decagon/decagon8.json). Both wan0201 and 4454aa also posted general arguments for dividing a regular $ab$-gon into $4a$ parts. The [project drawing](../decagon-8/) uses the rotation angle and translation direction found in kermanx’s example, with a different offset. Counting components of the interior, 4454aa’s example has 21, kermanx’s small example 24, and this repository’s example 242.
- **(5,4), (7,4), (9,4).** The project’s [pentagon](../pentagon.svg), [heptagon](../heptagon/) and [nonagon](../nonagon/) were released on [22 December](https://github.com/dtq1997/polygon-dissection/commit/475808d2aaf49fe1559f662de6690362eeb5465b) and [23 December 2026](https://github.com/dtq1997/polygon-dissection/commit/c9412cfcb311310ed7addfc874a6346b3097883e). [kermanx](https://github.com/kermanx/regular-polygon-dissections/tree/b5f1b1c66081ce1ae2e5576de67c051e032a8951) explicitly credits the pentagon coordinates and four motions from this project. See also [Kuyanov’s examples](https://www.facebook.com/share/p/14yryF6RaSr/) for the pentagon and heptagon.
- **(8,6), (12,9).** The illustrated project constructions are recorded in the [octagon](../octagon/) and [dodecagon](../dodecagon/) directories. Their respective releases are [2cc7c68](https://github.com/dtq1997/polygon-dissection/commit/2cc7c68e2bb2bc8bf0c3a940c1f3e50a42f989d6) and [86efbf3](https://github.com/dtq1997/polygon-dissection/commit/86efbf3d679ecf3a208e7a84386248735c7e80fb).
- **(10,6), (10,12), (12,10).** The [decagon in six](../decagon-6/), [decagon in twelve](../decagon-12/) and [dodecagon in ten](../dodecagon-10/) use project coordinate tables, [first released together](https://github.com/dtq1997/polygon-dissection/commit/67964cc86a573185e6ae3de3d047c5c1f0b32d8d). Later searches also tested kermanx’s line propagation. The published coordinates are separate from those comparison tests.
- **(5,30).** Kuyanov’s connected pentagon in fifteen prompted the question for thirty. The [project’s thirty-part solution](../pentagon-30/) uses three translates and ten images of each. Each part has 45 interior components. This count falls outside the odd-multiplier family above.

## Methods and the table

For three parts, [Bushra Basit and Zsolt Lángi](https://arxiv.org/abs/2109.14264) treated tiles homeomorphic to closed discs. The [project theorem](../RegularPolygon/Three.lean) allows disconnected finite polygonal unions. The [four-part proof](../RegularPolygon/Four.lean) draws on [Miklós Laczkovich’s circle squaring](https://doi.org/10.1515/crll.1990.404.77) and the matching approach of [Łukasz Grabowski, András Máthé and Oleg Pikhurko](https://annals.math.princeton.edu/2017/185-2/p06). For the graph theory see [W. T. Tutte](https://doi.org/10.1112/jlms/s1-22.2.107) and [Y. Cui and M. Kano](https://doi.org/10.1002/jgt.3190120305). The [formal argument](../OddFour/CopyCut.lean) uses Mathlib’s Tutte theorem.

The illustrations on the [results table](../table/table.zh-CN.svg) credit [Mikhail Patrakeev](https://kvantik.com/issue/pdf/2016-05.pdf#page=9) and [Fedor Kuyanov](https://github.com/kuyanov/mathpuz-solver/tree/main/shape-dividing). The (10,14) and (12,14) entries credit [Libra (yingqi-z20)](https://github.com/yingqi-z20/congruent-polygon-dissections/tree/6268c958b1847d7534e9d963d622cc59166c8469/concrete).
