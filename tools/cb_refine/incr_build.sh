#!/bin/bash
# usage: incr_build.sh ROOTMOD [CHANGED...]   (see incr_build.py)
source $(dirname $0)/lenv.sh
exec python3 -u $(dirname $0)/incr_build.py "$@"
