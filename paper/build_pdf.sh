#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")"
pdflatex -interaction=nonstopmode -halt-on-error TensorRank.tex
pdflatex -interaction=nonstopmode -halt-on-error TensorRank.tex
rm -f TensorRank.aux TensorRank.log TensorRank.out
echo "Built $(pwd)/TensorRank.pdf"
