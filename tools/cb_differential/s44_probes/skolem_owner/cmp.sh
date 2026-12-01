#!/bin/bash
# usage: cmp.sh OLD_BIN NEW_BIN files...  -- answers of two KM binaries on the default and nominals routes
S=/mnt/data1/leechuck/km-work/cb-algorithm-scratch/s44
export TMPDIR=$S/ptmp
O=$1; N=$2; shift 2
for f in "$@"; do
  b=$(echo $f | sed 's#.*/\([^/]*/[^/]*\)\.ofn#\1#; s#/#_#')
  for route in default nominals; do
    if [ $route = default ]; then a=""; else a="--route $route"; fi
    KMWRAP_BIN=$O timeout 30 $O classify $a --lines $f 2>/dev/null | grep -v "^DROPPED" | sort > cmp/$b.$route.old; eo=$?
    KMWRAP_BIN=$N timeout 30 $N classify $a --lines $f 2>/dev/null | grep -v "^DROPPED" | sort > cmp/$b.$route.new; en=$?
    if cmp -s cmp/$b.$route.old cmp/$b.$route.new; then r=SAME; else r=DIFF; fi
    echo "$f $route $r old_lines=$(wc -l < cmp/$b.$route.old) new_lines=$(wc -l < cmp/$b.$route.new)"
  done
done
echo CMP_DONE
