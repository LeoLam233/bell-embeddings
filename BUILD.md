# Build the manuscript

The LaTeX source contains both figures and the bibliography. Use TeX Live with
`latexmk`, `pdflatex`, the AMS article class and math packages, `newtx`,
`mathtools`, `microtype`, `booktabs`, `enumitem`, `needspace`, TikZ (`pgf`),
`geometry`, `hyperref`, and `bookmark`.

From a release checkout, verify the distributed files before recompiling.

~~~sh
sha256sum --check SHA256SUMS
~~~

Build the PDF from the repository root.

~~~sh
cd paper
latexmk -pdf -interaction=nonstopmode -halt-on-error -file-line-error \
  -pdflatex='pdflatex -no-shell-escape %O %S' bell-embeddings.tex
~~~

The command writes `paper/bell-embeddings.pdf`. The eight-page release PDF was
built with TeX Live 2026, pdfTeX 1.40.29, and latexmk 4.88. Build timestamps
and package or font versions can affect the SHA-256 of a rebuilt PDF.
