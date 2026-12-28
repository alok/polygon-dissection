# A regular heptagon in 21 congruent equilateral nonagons

[![All 21 pieces](equal.png)](equal.svg) | [![One of the 21 pieces highlighted](equal-focus.png)](equal-focus.svg)
:---: | :---:
[All 21 pieces · SVG](equal.svg) | [One piece highlighted · SVG](equal-focus.svg)

Each piece is a simple nine-sided polygon. All nine sides have the same length, and every interior edge meets a full edge of the neighbouring piece.

The glide reflection comes from **Fedor Kuyanov**’s [pentagon](https://www.facebook.com/photo/?fbid=122205450044597369&set=pcb.122205450134597369) and [nonagon](https://www.facebook.com/photo/?fbid=122205450038597369&set=pcb.122205450134597369) examples. His family already covers this piece count. The equilateral outline below and the drawings were developed in Qian Tang’s project. Both pictures were drawn from the coordinates. See the [source notes](../SOURCES.md#fedor-kuyanov).

## Drawing the tile

Write $r=\exp(2\pi i/7)$ and $\ell=|1-r|$. The outer heptagon has vertices $3r^j$ for $j=0,\ldots,6$.

Set $A=2+\bar r$, $B=1-r$, $a=(|A-B|-\ell)/2$ and $b=\sqrt{\ell^2-a^2}$. Draw the three equal steps

$$
A\ \longrightarrow\ A-a-ib\ \longrightarrow\ B+a-ib\ \longrightarrow\ B.
$$

Start at $3$, follow these four vertices in order, then follow their images under $z\mapsto 1+r(z-1)$ in reverse order. Close the outline at $3$.

For each point $z$ of this tile, use the three placements $z$, $G(z)$ and $G(G(z))$, where

$$
G(z)=1+2r-r\bar z.
$$

Rotate all three about the origin by multiples of $2\pi/7$ to obtain the 21 pieces.
