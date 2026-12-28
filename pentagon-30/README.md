# Regular pentagon in thirty parts

[Fedor Kuyanov’s connected fifteen-part dissection](https://www.facebook.com/photo/?fbid=122205450044597369&set=pcb.122205450134597369) motivated the question for thirty parts. His odd-multiplier family does not cover the multiplier six.

## 44-component construction

Adjusting the cuts near the outer edges gives a dissection of the regular pentagon into 30 congruent pieces, each with 44 connected interior components instead of 45 in the original version. Pieces may be disconnected, and all components of a single piece move together. Translating one piece twice in succession leaves 3 pieces, reflecting them together across an axis forms one petal of 6 pieces, and rotating that petal successively by 72° produces the five petals.

<a href="petals/pentagon-30.gif"><img src="petals/pentagon-30.gif" width="560" alt="Dissection of a regular pentagon into 30 congruent pieces with 44 connected interior components per piece"></a>

See the high-resolution [2300×2300 PNG](petals/pentagon-30.png), the exact coordinates for this version in [petals/cells.json](petals/cells.json), and the verification script [petals/certificate.py](petals/certificate.py).

## Original 45-component construction

This project’s drawing uses three translations and ten images of each translated copy. Every part has 45 interior components, all moved by a single isometry.

[Dissection](pentagon-30.png) · [One part](pentagon-30-focus.png) · [Coordinates](cells.json) · [Checker](certificate.py) · [Sources](../gallery/SOURCES.md)

[<img src="pentagon-30.png" width="660" alt="Regular pentagon divided into 30 congruent parts">](pentagon-30.png)

[<img src="pentagon-30-focus.png" width="870" alt="One part highlighted in the pentagon and shown separately with all 45 components">](pentagon-30-focus.png)

[Original SVG](pentagon-30.svg) · [One part in SVG](pentagon-30-focus.svg)
