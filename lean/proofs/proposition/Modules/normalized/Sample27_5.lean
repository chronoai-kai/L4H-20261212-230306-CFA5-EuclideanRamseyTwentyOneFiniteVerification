import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 529074000 (.node 232792560 (.node 68468400 (.leaf 0) (.leaf 166280400)) (.node 498841200 (.leaf 290990700) .empty)) (.node 740703600 (.node 698377680 (.leaf 581981400) .empty) (.node 931170240 (.leaf 831402000) .empty)))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 27 5 13967553600) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 1662804000 (.node 1437836400 (.node 1163962800 (.leaf 1041440400) (.leaf 1330243200)) (.node 1629547920 (.leaf 1496523600) .empty)) (.node 1862340480 (.node 1798851600 (.leaf 1745944200) .empty) (.node 1891439550 (.leaf 1880247600) .empty)))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 27 5 13967553600) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1018467450 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 27 5 13967553600) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 2327925600 (.node 2095133040 (.node 2036934900 (.leaf 2021619600) (.leaf 2059318800)) (.node 2238390000 (.leaf 2161645200) .empty)) (.node 2494206000 (.node 2417461200 (.leaf 2396394000) .empty) (.node 2618916300 (.leaf 2560718160) .empty)))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 27 5 13967553600) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 3491888400 (.node 2909907000 (.node 2826766800 (.leaf 2807204400) (.leaf 2856999600)) (.node 3068629200 (.leaf 3026303280) .empty)) (.node 3824449200 (.node 3765762000 (.leaf 3658168800) .empty) (.node 4073869800 (.leaf 3957473520) .empty)))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 27 5 13967553600) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 2793510720 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 27 5 13967553600) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 2010481200 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 27 5 13967553600) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 4387244400 (.node 4338406800 (.node 4208173200 (.leaf 4190266080) (.leaf 4219365150)) (.node 4364860500 (.leaf 4349545200) .empty)) (.node 4566315600 (.node 4489570800 (.leaf 4423058640) .empty) (.node 4745386800 (.leaf 4655851200) .empty)))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 27 5 13967553600) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 5184925200 (.node 5121436320 (.node 4946841900 (.leaf 4888643760) (.leaf 5005040040)) (.node 5154692400 (.leaf 5135130000) .empty)) (.node 5354228880 (.node 5329724400 (.leaf 5237832600) .empty) (.node 5653533600 (.leaf 5396554800) .empty)))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 27 5 13967553600) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 4822131600 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 27 5 13967553600) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 6454702800 (.node 6243073200 (.node 6093687600 (.leaf 5986094400) (.leaf 6152374800)) (.node 6401795400 (.leaf 6285399120) .empty)) (.node 6518191680 (.node 6504498000 (.leaf 6484935600) .empty) (.node 6692786100 (.leaf 6547290750) .empty)))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 27 5 13967553600) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 7216569360 (.node 6983776800 (.node 6817496400 (.leaf 6750984240) (.leaf 6894241200)) (.node 7150057200 (.leaf 7073312400) .empty)) (.node 7420262850 (.node 7274767500 (.leaf 7252383600) .empty) (.node 7463055600 (.leaf 7449361920) .empty)))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 27 5 13967553600) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 6715170000 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 27 5 13967553600) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 5819814000 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 27 5 13967553600) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 4126777200 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 27 5 13967553600) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 8147739600 (.node 7682154480 (.node 7565758200 (.leaf 7512850800) (.leaf 7657650000)) (.node 7981459200 (.leaf 7724480400) .empty)) (.node 16528271760 (.node 16461759600 (.leaf 16385014800) .empty) (.node 16612923600 (.leaf 16564086000) .empty)))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 27 5 13967553600) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 16993856880 (.node 16877460600 (.node 16761064320 (.leaf 16743157200) (.leaf 16824553200)) (.node 16960600800 (.leaf 16922228400) .empty)) (.node 17293161600 (.node 17185568400 (.leaf 17126881200) .empty) (.node 17575838280 (.leaf 17459442000) .empty)))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 27 5 13967553600) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 16731965250 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 27 5 13967553600) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 17882701200 (.node 17692234560 (.node 17604937350 (.leaf 17596378800) (.leaf 17671071600)) (.node 17792002800 (.leaf 17750432700) .empty)) (.node 18124563600 (.node 18041423400 (.leaf 17925027120) .empty) (.node 18390612240 (.leaf 18332414100) .empty)))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 27 5 13967553600) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 18892011600 (.node 18712940400 (.node 18562143600 (.leaf 18554936400) (.leaf 18623404800)) (.node 18856197360 (.leaf 18789685200) .empty)) (.node 19088989920 (.node 19071082800 (.leaf 18940849200) .empty) (.node 19152478800 (.leaf 19122246000) .empty)))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 27 5 13967553600) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 18457124400 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 27 5 13967553600) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 17581964400 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 27 5 13967553600) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 19924304400 (.node 19454806800 (.node 19288526400 (.leaf 19250154000) (.leaf 19321782480)) (.node 19787367600 (.leaf 19621087200) .empty)) (.node 20020160160 (.node 19998997200 (.leaf 19932862950) .empty) (.node 20119928400 (.leaf 20078358300) .empty)))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 27 5 13967553600) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 20882862000 (.node 20660339700 (.node 20369349000 (.leaf 20252952720) (.leaf 20452489200)) (.node 20785050000 (.leaf 20718537840) .empty)) (.node 21184122960 (.node 20951330400 (.leaf 20890069200) .empty) (.node 21268774800 (.leaf 21219937200) .empty)))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 27 5 13967553600) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 20210626800 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 27 5 13967553600) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 21616452000 (.node 21480404400 (.node 21416915520 (.leaf 21399008400) (.leaf 21450171600)) (.node 21578079600 (.leaf 21533311800) .empty)) (.node 21782732400 (.node 21757150800 (.leaf 21649708080) .empty) (.node 22115293200 (.leaf 21870248400) .empty)))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 27 5 13967553600) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 22538552400 (.node 22348085760 (.node 22326922800 (.leaf 22260788550) .empty) (.node 22447854000 (.leaf 22406283900) .empty)) (.node 22780414800 (.node 22697274600 (.leaf 22580878320) .empty) (.node 23046463440 (.leaf 22988265300) .empty)))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 27 5 13967553600) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 22252230000 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 27 5 13967553600) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 21293672400 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 27 5 13967553600) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 19205386200 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 27 5 13967553600) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 7482618000 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 27 5 13967553600) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 23611816800 (.node 23512048560 (.node 23279256000 (.leaf 23133760650) (.leaf 23385070800)) (.node 23596700400 (.leaf 23547862800) .empty)) (.node 23744841120 (.node 23726934000 (.leaf 23621598000) .empty) (.node 23861237400 (.leaf 23778097200) .empty)))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 27 5 13967553600) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 24580155600 (.node 24110658000 (.node 23977633680 (.leaf 23944377600) (.leaf 24085076400)) (.node 24443218800 (.leaf 24198174000) .empty)) (.node 24676011360 (.node 24654848400 (.leaf 24588714150) .empty) (.node 24775779600 (.leaf 24734209500) .empty)))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 27 5 13967553600) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 23906005200 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 27 5 13967553600) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 25374389040 (.node 25108340400 (.node 24990966000 (.leaf 24908803920) (.leaf 25025200200)) (.node 25316190900 (.leaf 25178353200) .empty)) (.node 25607181600 (.node 25461686250 (.leaf 25440901200) .empty) (.node 25839974160 (.leaf 25712996400) .empty)))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 27 5 13967553600) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 26233930800 (.node 26072766720 (.node 25949523600 (.leaf 25939742400) (.leaf 26054859600)) (.node 26189163000 (.leaf 26106022800) .empty)) (.node 26413002000 (.node 26305559280 (.leaf 26272303200) .empty) (.node 26771144400 (.leaf 26592073200) .empty)))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 27 5 13967553600) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 25924626000 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 27 5 13967553600) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 24866478000 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 27 5 13967553600) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 27353125800 (.node 27194403600 (.node 27062135100 (.leaf 27003936960) (.leaf 27103705200)) (.node 27318891600 (.leaf 27236729520) .empty)) (.node 27644116500 (.node 27506278800 (.leaf 27436266000) .empty) (.node 27768826800 (.leaf 27702314640) .empty)))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 27 5 13967553600) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 28277449200 (.node 28167899760 (.node 28040922000 (.leaf 27935107200) (.leaf 28101387600)) (.node 28267668000 (.leaf 28252551600) .empty)) (.node 28486458000 (.node 28433948400 (.leaf 28382785200) .empty) (.node 28561856400 (.leaf 28517088600) .empty)))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 27 5 13967553600) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 27789611850 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 27 5 13967553600) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 29331862560 (.node 28919998800 (.node 28688259600 (.leaf 28633484880) (.leaf 28740927600)) (.node 29310699600 (.leaf 29099070000) .empty)) (.node 29564655120 (.node 29431630800 (.leaf 29390060700) .empty) (.node 29681051400 (.leaf 29646817200) .empty)))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 27 5 13967553600) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 30429313200 (.node 30146636520 (.node 30030240240 (.leaf 29972042100) (.leaf 30117537450)) (.node 30368847600 (.leaf 30263032800) .empty)) (.node 30595593600 (.node 30580477200 (.leaf 30495825360) .empty) (.node 30814383600 (.leaf 30761874000) .empty)))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 27 5 13967553600) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 29764191600 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 27 5 13967553600) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 28600228800 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 27 5 13967553600) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 26982774000 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 27 5 13967553600) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 31426995600 (.node 31016185200 (.node 30961410480 (.leaf 30889782000) (.leaf 30990509550)) (.node 31247924400 (.leaf 31068853200) .empty)) (.node 31717986300 (.node 31659788160 (.leaf 31638625200) .empty) (.node 31794562800 (.leaf 31759556400) .empty)))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 27 5 13967553600) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 32590958400 (.node 32358165840 (.node 32008977000 (.leaf 31974742800) (.leaf 32092117200)) (.node 32445463050 (.leaf 32385553200) .empty)) (.node 32823750960 (.node 32757238800 (.leaf 32696773200) .empty) (.node 32923519200 (.leaf 32908402800) .empty)))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 27 5 13967553600) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 31892580720 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 27 5 13967553600) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 33422360400 (.node 33318435150 (.node 33217707600 (.leaf 33172939800) (.leaf 33289336080)) (.node 33396778800 (.leaf 33344110800) .empty)) (.node 33754921200 (.node 33575850000 (.leaf 33463930500) .empty) (.node 33987713760 (.leaf 33966550800) .empty)))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 27 5 13967553600) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 34713478800 (.node 34336902600 (.node 34122488400 (.leaf 34087482000) (.leaf 34220506320)) (.node 34686091440 (.leaf 34420042800) .empty)) (.node 35024698800 (.node 34918884000 (.leaf 34813069200) .empty) (.node 35102667600 (.leaf 35085164400) .empty)))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 27 5 13967553600) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 34045911900 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 27 5 13967553600) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 33089799600 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 27 5 13967553600) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 35750286000 (.node 35646360750 (.node 35500865400 (.leaf 35251444800) (.leaf 35617261680)) (.node 35724704400 (.leaf 35672036400) .empty)) (.node 36082846800 (.node 35903775600 (.leaf 35791856100) .empty) (.node 36294476400 (.leaf 36261918000) .empty)))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 27 5 13967553600) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 37014017040 (.node 36548431920 (.node 36415407600 (.leaf 36373837500) (.leaf 36432035640)) (.node 36747968400 (.leaf 36664828200) .empty)) (.node 37140994800 (.node 37080529200 (.leaf 37041404400) .empty) (.node 37352624400 (.leaf 37246809600) .empty)))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 27 5 13967553600) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 36315639360 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 27 5 13967553600) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 38052630000 (.node 37828791000 (.node 37479602160 (.leaf 37430593200) (.leaf 37579370400)) (.node 37974286350 (.leaf 37945187280) .empty)) (.node 38231701200 (.node 38119781700 (.leaf 38078211600) .empty) (.node 38589843600 (.leaf 38410772400) .empty)))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 27 5 13967553600) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 38992753800 (.node 38743333200 (.node 38701763100 (.leaf 38643564960) .empty) (.node 38876357520 (.leaf 38847258450) .empty)) (.node 39408454800 (.node 39369330000 (.leaf 39341942640) .empty) (.node 39574735200 (.leaf 39468920400) .empty)))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 27 5 13967553600) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 38622402000 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 27 5 13967553600) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 37413090000 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 27 5 13967553600) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 35151676560 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 27 5 13967553600) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 30845014200 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 27 5 13967553600) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 23112975600 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 27 5 13967553600) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (27 * maximumGapScale : ℕ) 21
      (5 * (maximumGapScale / 10) : ℕ) 36082846800 =
      [0, 4655851200, 4655851200, 6983776800, 6983776800, 13967553600, 13967553600, 20951330400, 20951330400, 25607181600, 25607181600, 25607181600, 25607181600, 25607181600, 27935107200, 27935107200, 41902660800, 41902660800, 48886437600, 55870214400, 55870214400] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 27 5 36082846800 = 13967553600 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 27 5 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 27 5 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 27 5 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 27 5 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 27 5 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 27 5 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 27 5 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 27 5 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 27 5 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 27 5 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 27 5 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 27 5 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 27 5 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 27 5 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 27 5 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 27 5 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 27 5 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 27 5 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 27 5 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 27 5 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 27 5 20 phases = true := by
  decide +kernel

theorem exactSample_27_5 :
    ramseyMaxGap ((27 : ℕ) : ℝ) 21 (((5 : ℕ) : ℝ)/10) =
      ((13967553600 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 27 5 (by decide) 13967553600 36082846800 phases ?_ phasesBound witnessGap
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
