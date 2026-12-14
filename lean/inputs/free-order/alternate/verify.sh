#!/bin/sh
# Run from any location. The compiler must support signed __int128.
set -eu
cd "$(dirname "$0")"
build=$(mktemp -d "./verify-build.XXXXXXXX")
trap 'rm -f "$build/small" "$build/large"; rmdir "$build"' EXIT
compiler=${CXX:-g++}
python3 -I -B check_root.py
"$compiler" -std=c++17 -O2 -Wall -Wextra -Wconversion -fsanitize=undefined -fno-sanitize-recover=all -D_GLIBCXX_ASSERTIONS check_small.cpp -o "$build/small"
"$build/small"
"$compiler" -std=c++17 -O2 -Wall -Wextra -Wconversion -fsanitize=undefined -fno-sanitize-recover=all -D_GLIBCXX_ASSERTIONS check_large.cpp -o "$build/large"
"$build/large" < ../boxes.txt
echo "PASS   all three numerical checks"
