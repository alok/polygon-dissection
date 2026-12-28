#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."

lake build RegularDissection.Seven RegularDissection.WholeSeven \
  RegularDissection.RadiusThree RegularDissection.PentagonGlide \
  RegularDissection.United27

mkdir -p .lake/build/lib/lean/Euler
for name in Whole TwelveBase TwelveArea TwelveData TwelveMoves TwelveNine Small Criteria; do
  lake env lean -DwarningAsError=true \
    -o ".lake/build/lib/lean/Euler/$name.olean" "Euler/$name.lean"
done
