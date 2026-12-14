import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 232792560 (.node 166280400 (.node 77597520 (.leaf 0) (.leaf 129329200)) (.node 193993800 (.leaf 183783600) .empty)) (.node 317444400 (.node 290990700 (.leaf 258658400) .empty) (.node 387987600 (.leaf 332560800) .empty)))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 13 5 6983776800) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 698377680 (.node 581981400 (.node 479278800 (.leaf 465585120) (.leaf 498841200)) (.node 665121600 (.leaf 646646000) .empty)) (.node 831402000 (.node 775975200 (.leaf 740703600) .empty) (.node 905304400 (.leaf 872972100) .empty)))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 13 5 6983776800) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 436486050 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 13 5 6983776800) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 1309458150 (.node 1041440400 (.node 997682400 (.leaf 952333200) (.leaf 1027026000)) (.node 1293292000 (.leaf 1163962800) .empty)) (.node 1396755360 (.node 1375592400 (.leaf 1357956600) .empty) (.node 1454953500 (.leaf 1422621200) .empty)))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 13 5 6983776800) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 1681279600 (.node 1574773200 (.node 1551950400 (.leaf 1496523600) .empty) (.node 1629547920 (.leaf 1587222000) .empty)) (.node 1776574800 (.node 1745944200 (.leaf 1711710000) .empty) (.node 1798851600 (.leaf 1784742960) .empty)))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 13 5 6983776800) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 1474352880 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 13 5 6983776800) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 931170240 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 13 5 6983776800) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 2161645200 (.node 2036934900 (.node 1939938000 (.leaf 1862340480) (.leaf 2010481200)) (.node 2133931800 (.leaf 2095133040) .empty)) (.node 2222110800 (.node 2198596400 (.leaf 2182430250) .empty) (.node 2327925600 (.leaf 2259457200) .empty)))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 13 5 6983776800) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 2586584000 (.node 2494206000 (.node 2457254800 (.leaf 2444321880) .empty) (.node 2560718160 (.leaf 2521919400) .empty)) (.node 2645370000 (.node 2634231600 (.leaf 2618916300) .empty) (.node 2715913200 (.leaf 2660486400) .empty)))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 13 5 6983776800) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 2405523120 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 13 5 6983776800) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 3068629200 (.node 2974571600 (.node 2826766800 (.leaf 2807204400) (.leaf 2909907000)) (.node 3026303280 (.leaf 2993047200) .empty)) (.node 3181498320 (.node 3159327600 (.leaf 3103900800) .empty) (.node 3233230000 (.leaf 3200897700) .empty)))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 13 5 6983776800) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 3685882200 (.node 3491888400 (.node 3369366000 (.leaf 3354951600) .empty) (.node 3637383750 (.leaf 3621217600) .empty)) (.node 3750546800 (.node 3724680960 (.leaf 3703518000) .empty) (.node 3802278480 (.leaf 3782879100) .empty)))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 13 5 6983776800) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 3259095840 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 13 5 6983776800) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 2764411650 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 13 5 6983776800) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 1829084400 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 13 5 6983776800) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 4112668560 (.node 4009205200 (.node 3915147600 (.leaf 3879876000) (.leaf 3957473520)) (.node 4073869800 (.leaf 4039635600) .empty)) (.node 4190266080 (.node 4157010000 (.leaf 4126777200) .empty) (.node 4227022800 (.leaf 4219365150) .empty)))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 13 5 6983776800) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 4489570800 (.node 4364860500 (.node 4338406800 (.leaf 4323290400) .empty) (.node 4461857400 (.leaf 4423058640) .empty)) (.node 4587382800 (.node 4550036400 (.leaf 4526522000) .empty) (.node 4733448720 (.leaf 4655851200) .empty)))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 13 5 6983776800) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 4267863600 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 13 5 6983776800) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 4973295600 (.node 4888643760 (.node 4822131600 (.leaf 4785180400) (.leaf 4849845000)) (.node 4962157200 (.leaf 4946841900) .empty)) (.node 5092337250 (.node 5043838800 (.leaf 4988412000) .empty) (.node 5154692400 (.leaf 5135130000) .empty)))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 13 5 6983776800) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 5396554800 (.node 5302497200 (.node 5272066800 (.leaf 5237832600) .empty) (.node 5354228880 (.leaf 5320972800) .empty)) (.node 5487253200 (.node 5470625160 (.leaf 5431826400) .empty) (.node 5528823300 (.leaf 5509423920) .empty)))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 13 5 6983776800) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 5199033840 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 13 5 6983776800) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 4761666000 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 13 5 6983776800) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 6110804700 (.node 5965309350 (.node 5819814000 (.leaf 5587021440) (.leaf 5949143200)) (.node 6078472400 (.leaf 6052606560) .empty)) (.node 6207801600 (.node 6152374800 (.leaf 6130204080) .empty) (.node 6285399120 (.leaf 6243073200) .empty)))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 13 5 6983776800) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 6518191680 (.node 6440594160 (.node 6401795400 (.leaf 6367561200) .empty) (.node 6484935600 (.leaf 6454702800) .empty)) (.node 6595789200 (.node 6554948400 (.leaf 6547290750) .empty) (.node 6666332400 (.leaf 6651216000) .empty)))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 13 5 6983776800) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 6337130800 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 13 5 6983776800) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 6983776800 (.node 6854447600 (.node 6789783000 (.leaf 6750984240) (.leaf 6817496400)) (.node 6915308400 (.leaf 6877962000) .empty)) (.node 14096882800 (.node 14073368400 (.leaf 14036022000) .empty) (.node 14133834000 (.leaf 14113048950) .empty)))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 13 5 6983776800) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 14466394800 (.node 14258544300 (.node 14200346160 (.leaf 14172958800) .empty) (.node 14433138720 (.leaf 14355541200) .empty)) (.node 14518904400 (.node 14510736240 (.leaf 14496627600) .empty) (.node 14614199600 (.leaf 14549535000) .empty)))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 13 5 6983776800) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 14161547400 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 13 5 6983776800) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 6692786100 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 13 5 6983776800) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 5561155600 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 13 5 6983776800) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 3824449200 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 13 5 6983776800) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 14872858000 (.node 14798955600 (.node 14720706000 (.leaf 14708257200) (.leaf 14743528800)) (.node 14840525700 (.leaf 14821126320) .empty)) (.node 14986021050 (.node 14937522600 (.leaf 14919886800) .empty) (.node 15268453200 (.leaf 15131516400) .empty)))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 13 5 6983776800) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 15422507100 (.node 15364308960 (.node 15325510200 (.leaf 15297796800) (.leaf 15343146000)) (.node 15390174800 (.leaf 15376561200) .empty)) (.node 15554775600 (.node 15519504000 (.leaf 15464077200) .empty) (.node 15597101520 (.leaf 15568002450) .empty)))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 13 5 6983776800) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 15286711440 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 13 5 6983776800) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 15907491600 (.node 15796638000 (.node 15713497800 (.leaf 15648833200) (.leaf 15766405200)) (.node 15829894080 (.leaf 15816200400) .empty)) (.node 15978034800 (.node 15962918400 (.leaf 15953137200) .empty) (.node 16036820800 (.leaf 16004488500) .empty)))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 13 5 6983776800) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 16401294000 (.node 16166150000 (.node 16129198800 (.leaf 16111695600) .empty) (.node 16295479200 (.leaf 16217881680) .empty)) (.node 16461759600 (.node 16440974550 (.leaf 16424808400) .empty) (.node 16500884400 (.leaf 16489473000) .empty)))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 13 5 6983776800) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 16062686640 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 13 5 6983776800) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 15630357600 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 13 5 6983776800) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 16877460600 (.node 16794320400 (.node 16683466800 (.leaf 16586469900) (.leaf 16761064320)) (.node 16838661840 (.leaf 16824553200) .empty)) (.node 16993856880 (.node 16969352400 (.leaf 16942125200) .empty) (.node 17071454400 (.leaf 17048631600) .empty)))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 13 5 6983776800) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 17304246960 (.node 17247812400 (.node 17200783600 (.leaf 17168451300) .empty) (.node 17293161600 (.leaf 17265448200) .empty)) (.node 17575838280 (.node 17459442000 (.leaf 17313946650) .empty) (.node 17614637040 (.leaf 17596378800) .empty)))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 13 5 6983776800) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 17126881200 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 13 5 6983776800) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 17750432700 (.node 17704486800 (.node 17671071600 (.leaf 17653435800) (.leaf 17692234560)) (.node 17733315600 (.leaf 17718100400) .empty)) (.node 17882701200 (.node 17847429600 (.leaf 17792002800) .empty) (.node 17925027120 (.leaf 17895928050) .empty)))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 13 5 6983776800) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 18157819680 (.node 18094330800 (.node 18041423400 (.leaf 17976758800) .empty) (.node 18124563600 (.leaf 18106088000) .empty)) (.node 18290844000 (.node 18281062800 (.leaf 18235417200) .empty) (.node 18332414100 (.leaf 18305960400) .empty)))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 13 5 6983776800) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 17958283200 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 13 5 6983776800) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 17625722400 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 13 5 6983776800) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 16528271760 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 13 5 6983776800) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 18729219600 (.node 18545807280 (.node 18494075600 (.leaf 18457124400) (.leaf 18517590000)) (.node 18623404800 (.leaf 18562143600) .empty)) (.node 18789685200 (.node 18768900150 (.leaf 18752734000) .empty) (.node 18828810000 (.leaf 18817398600) .empty)))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 13 5 6983776800) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 19205386200 (.node 19088989920 (.node 19011392400 (.leaf 18914395500) .empty) (.node 19152478800 (.leaf 19122246000) .empty)) (.node 19321782480 (.node 19297278000 (.leaf 19270050800) .empty) (.node 19376557200 (.leaf 19350881550) .empty)))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 13 5 6983776800) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 18856197360 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 13 5 6983776800) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 19593373800 (.node 19528709200 (.node 19496376900 (.leaf 19454806800) (.leaf 19513494000)) (.node 19575738000 (.leaf 19554575040) .empty)) (.node 19787367600 (.node 19632172560 (.leaf 19621087200) .empty) (.node 19953648000 (.leaf 19942562640) .empty)))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 13 5 6983776800) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 20119928400 (.node 20046026000 (.node 20020160160 (.leaf 19998997200) .empty) (.node 20078358300 (.leaf 20061241200) .empty)) (.node 20210626800 (.node 20175355200 (.leaf 20154934800) .empty) (.node 20252952720 (.leaf 20223853650) .empty)))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 13 5 6983776800) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 19981361400 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 13 5 6983776800) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 19399380000 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 13 5 6983776800) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 20563342800 (.node 20434013600 (.node 20369349000 (.leaf 20304684400) (.leaf 20422256400)) (.node 20485745280 (.leaf 20452489200) .empty)) (.node 20633886000 (.node 20608988400 (.leaf 20602141560) .empty) (.node 20718537840 (.leaf 20660339700) .empty)))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 13 5 6983776800) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 21057145200 (.node 20873732880 (.node 20845515600 (.leaf 20822001200) .empty) (.node 20951330400 (.leaf 20890069200) .empty)) (.node 21117610800 (.node 21096825750 (.leaf 21080659600) .empty) (.node 21184122960 (.leaf 21156735600) .empty)))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 13 5 6983776800) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 20785050000 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 13 5 6983776800) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 21480404400 (.node 21416915520 (.node 21293672400 (.leaf 21268774800) (.leaf 21339318000)) (.node 21468647200 (.leaf 21450171600) .empty)) (.node 21616452000 (.node 21597976400 (.leaf 21533311800) .empty) (.node 21678807150 (.leaf 21649708080) .empty)))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 13 5 6983776800) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 21882500640 (.node 21824302500 (.node 21782732400 (.leaf 21747726000) .empty) (.node 21856634800 (.leaf 21841419600) .empty)) (.node 21949012800 (.node 21921299400 (.leaf 21903663600) .empty) (.node 22115293200 (.leaf 21960098160) .empty)))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 13 5 6983776800) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 21727305600 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 13 5 6983776800) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 21242321100 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 13 5 6983776800) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 20286208800 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 13 5 6983776800) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 18390612240 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 13 5 6983776800) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 14665931280 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 13 5 6983776800) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (13 * maximumGapScale : ℕ) 21
      (5 * (maximumGapScale / 10) : ℕ) 1163962800 =
      [0, 0, 0, 6983776800, 6983776800, 6983776800, 11639628000, 11639628000, 16295479200, 16295479200, 16295479200, 23279256000, 23279256000, 23279256000, 25607181600, 25607181600, 25607181600, 25607181600, 27935107200, 27935107200, 27935107200] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 13 5 1163962800 = 6983776800 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 13 5 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 13 5 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 13 5 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 13 5 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 13 5 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 13 5 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 13 5 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 13 5 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 13 5 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 13 5 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 13 5 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 13 5 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 13 5 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 13 5 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 13 5 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 13 5 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 13 5 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 13 5 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 13 5 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 13 5 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 13 5 20 phases = true := by
  decide +kernel

theorem exactSample_13_5 :
    ramseyMaxGap ((13 : ℕ) : ℝ) 21 (((5 : ℕ) : ℝ)/10) =
      ((6983776800 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 13 5 (by decide) 6983776800 1163962800 phases ?_ phasesBound witnessGap
  intro column
  fin_cases column
  · exact cover_0
  · exact cover_1
  · exact cover_2
  · exact cover_3
  · exact cover_4
  · exact cover_5
  · exact cover_6
  · exact cover_7
  · exact cover_8
  · exact cover_9
  · exact cover_10
  · exact cover_11
  · exact cover_12
  · exact cover_13
  · exact cover_14
  · exact cover_15
  · exact cover_16
  · exact cover_17
  · exact cover_18
  · exact cover_19
  · exact cover_20
