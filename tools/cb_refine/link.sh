#!/bin/bash
# compile changed modules' C to objects and relink cbalg-cert-check into $1
set -e
source $(dirname $0)/lenv.sh
LEANC=$(dirname $LEAN)/leanc
cd $W
for m in "${@:2}"; do f=.lake/build/ir/${m//./\/}.c; echo "cc $f"; $LEANC -c -o $f.o.export $f -O3 -DNDEBUG -DLEAN_EXPORTING; done
R=${CBALG_LINK_RSP:-$W/.lake/build/cbalg-link.rsp}
sed 's#/mnt/data2/leechuck/km-work/goal-lean-completeness-cache/packages/plausible/#/mnt/data1/leechuck/km-work/plausible-build/#g' .lake/build/bin/cbalg-cert-check.rsp > $R
sed -i "s|\"$W/.lake/build/ir/ContextCalculus/CBAlg/CertCheckE.c.o.export\"|\"$W/.lake/build/ir/ContextCalculus/CBAlg/EqNoOffer.c.o.export\" \"$W/.lake/build/ir/ContextCalculus/CBAlg/CertHistE.c.o.export\" \"$W/.lake/build/ir/ContextCalculus/CBAlg/FrontCheckE.c.o.export\" \"$W/.lake/build/ir/ContextCalculus/CBAlg/FrontTrans.c.o.export\" \"$W/.lake/build/ir/ContextCalculus/CBAlg/FrontTransX.c.o.export\" \"$W/.lake/build/ir/ContextCalculus/CBAlg/FrontCheckT.c.o.export\" \"$W/.lake/build/ir/ContextCalculus/CBAlg/FrontRIA.c.o.export\" \"$W/.lake/build/ir/ContextCalculus/CBAlg/FrontRIAX.c.o.export\" \"$W/.lake/build/ir/ContextCalculus/CBAlg/FrontCheckR.c.o.export\" \"$W/.lake/build/ir/ContextCalculus/CBAlg/FrontCheckQ.c.o.export\" \"$W/.lake/build/ir/ContextCalculus/CBAlg/FrontCheckA.c.o.export\" \"$W/.lake/build/ir/ContextCalculus/CBAlg/FrontCheckN.c.o.export\" \"$W/.lake/build/ir/ContextCalculus/CBAlg/FrontNom.c.o.export\" \"$W/.lake/build/ir/ContextCalculus/CBAlg/FrontNomQ.c.o.export\" \"$W/.lake/build/ir/ContextCalculus/CBAlg/FrontSelf.c.o.export\" \"$W/.lake/build/ir/ContextCalculus/CBAlg/FrontSelfN.c.o.export\" \"$W/.lake/build/ir/ContextCalculus/CBAlg/FrontRIABuild.c.o.export\" \"$W/.lake/build/ir/ContextCalculus/CBAlg/FrontRIARep.c.o.export\" \"$W/.lake/build/ir/ContextCalculus/CBAlg/FrontRIAAll.c.o.export\" \"$W/.lake/build/ir/ContextCalculus/CBAlg/FrontSRIQ.c.o.export\" \"$W/.lake/build/ir/ContextCalculus/CBAlg/FrontSelfE.c.o.export\" \"$W/.lake/build/ir/ContextCalculus/CBAlg/FrontSelfQ.c.o.export\" \"$W/.lake/build/ir/ContextCalculus/CBAlg/FrontSelfNQ.c.o.export\" &|" $R
grep -c EqNoOffer $R
$LEANC -o $1 @$R
ls -la $1
