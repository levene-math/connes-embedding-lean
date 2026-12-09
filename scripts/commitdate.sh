#!/bin/sh
# Writes blueprint/src/commitdate.tex: the date of HEAD and its 7-digit abbreviated hash linked to the commit page, for the title page of the pdf.
# Run before building the blueprint. Without the file the pdf says that it has no commit information.
set -e
cd "$(git rev-parse --show-toplevel)"
date=$(LC_ALL=C git log -1 --date=format:'%-d %B %Y' --format=%cd)
full=$(git rev-parse HEAD)
hash=$(git rev-parse --short=7 HEAD)
mod=
[ -z "$(git status --porcelain --untracked-files=no)" ] || mod=' (with uncommitted changes)'
printf '%s, commit \\href{https://github.com/levene-math/connes-embedding-lean/commit/%s}{\\texttt{%s}}%s' "$date" "$full" "$hash" "$mod" > blueprint/src/commitdate.tex
