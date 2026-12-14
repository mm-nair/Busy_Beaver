#!/usr/bin/env bash
set -euo pipefail
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
curl -sfL "https://docs.google.com/spreadsheets/d/1mMp8bAcTFT91j7azn72liX8NSTwc2E_ozKnOGTfRCfw/export?format=csv&gid=1330361301" -o "$HERE/data/sheet.csv"
curl -sfL "https://raw.githubusercontent.com/fractal-geometry-explorer/busy-beaver-explorer/main/holdouts/BB6_holdouts_515.txt" -o "$HERE/data/BB6_holdouts_515.txt"
echo "fetched sheet.csv and BB6_holdouts_515.txt into $HERE/data"
