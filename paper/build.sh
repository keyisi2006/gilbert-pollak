#!/bin/sh
set -eu
cd "$(dirname "$0")"
mkdir -p build
for pass in 1 2 3
do
    pdflatex -file-line-error -halt-on-error -interaction=nonstopmode \
        -output-directory=build steiner-ratio.tex >build/render.log 2>&1 || {
        tail -45 build/render.log
        exit 1
    }
done
if grep -E 'Missing character|undefined references|Overfull|multiply defined|Rerun to get|has been referenced but does not exist' build/render.log
then
    echo "Check build/render.log for typesetting errors." >&2
    exit 1
fi
cp build/steiner-ratio.pdf steiner-ratio-en.pdf
grep 'Output written on' build/render.log
