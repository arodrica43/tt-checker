# Building the article PDF

Source: `tt-checker.tex`

## Requirements

- A LaTeX distribution with `pdflatex` (TeX Live, MiKTeX, etc.)
- Packages: `geometry`, `hyperref`, `booktabs`, `listings`, `microtype`, `lmodern` (standard in most distributions)

## Build

From this directory:

```bash
pdflatex tt-checker.tex
pdflatex tt-checker.tex
```

The second pass resolves cross-references. Output: `tt-checker.pdf`.

On Windows (PowerShell):

```powershell
cd docs\paper
pdflatex tt-checker.tex
pdflatex tt-checker.tex
```

## Makefile (optional)

If `make` is available:

```bash
make
```

## Content note

The article describes only what is implemented and tested in the repository. It explicitly distinguishes regression evidence from formal metatheory. Rebuild the PDF after major test-count or architecture changes and update the abstract if the HSpec example count changes.
