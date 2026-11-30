#!/bin/bash
# one dump file per engine invocation
n=$(mktemp -p $KM_SEP_DIR eng.XXXX)
echo "$@" > $n.args
${KMWRAP_BIN} engine "$@" 2> $n.err
