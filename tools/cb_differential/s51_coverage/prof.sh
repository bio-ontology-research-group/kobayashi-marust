#!/bin/bash
KM=/mnt/data1/leechuck/km-work/wt/cb-algorithm/engine/target/release/km
F=/mnt/data2/workspaces/leechuck/software/kobayashi-marust/v150-corpus/files
mkdir -p prof
cat dec_open.txt | xargs -P 3 -I{} sh -c "timeout 300 $KM profile $F/{}.owl > prof/{}.json 2>prof/{}.err"
echo done
