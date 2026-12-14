import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 698377680 (.node 99768240 (.node 58198140 (.leaf 0) (.leaf 66512160)) (.node 286513920 (.leaf 116396280) (.leaf 465585120))) (.node 1018467450 (.node 895356000 (.leaf 794233440) (.leaf 997682400)) (.node 1163962800 (.leaf 1064194560) (.leaf 1354429440))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 45 4 19787367600) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 2327925600 (.node 1928852640 (.node 1862340480 (.leaf 1566059040) (.leaf 1920538620)) (.node 1978736760 (.leaf 1962108720) (.leaf 2148854400))) (.node 2757696480 (.node 2560718160 (.leaf 2499456960) (.leaf 2656573920)) (.node 2860022880 (.leaf 2793510720) .empty)))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 45 4 19787367600) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1396755360 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 45 4 19787367600) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 3782879100 (.node 3259095840 (.node 3216769920 (.leaf 2926535040) (.leaf 3231708480)) (.node 3491888400 (.leaf 3428399520) (.leaf 3724680960))) (.node 4190266080 (.node 3841077240 (.leaf 3824449200) (.leaf 4011194880)) (.node 4423058640 (.leaf 4361797440) .empty)))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 45 4 19787367600) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 5290740000 (.node 4788875520 (.node 4722363360 (.leaf 4655851200) (.leaf 4743148410)) (.node 5094048960 (.leaf 5079110400) (.leaf 5121436320))) (.node 5686789680 (.node 5587021440 (.leaf 5354228880) (.leaf 5645219580)) (.node 5720045760 (.leaf 5703417720) .empty)))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 45 4 19787367600) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 4620036960 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 45 4 19787367600) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 2880807930 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 45 4 19787367600) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 6983776800 (.node 6584703840 (.node 6482377440 (.leaf 6285399120) (.leaf 6518191680)) (.node 6941450880 (.leaf 6651216000) (.leaf 6956389440))) (.node 7449361920 (.node 7153080480 (.leaf 7091219520) (.leaf 7216569360)) (.node 7565758200 (.leaf 7549130160) .empty)))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 45 4 19787367600) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 8613324720 (.node 8344717920 (.node 8012964960 (.leaf 7914947040) (.leaf 8147739600)) (.node 8447044320 (.leaf 8380532160) (.leaf 8513556480))) (.node 8953560000 (.node 8818729920 (.leaf 8803791360) (.leaf 8846117280)) (.node 9078909840 (.leaf 9015420960) .empty)))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 45 4 19787367600) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 7582386240 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 45 4 19787367600) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 10010080080 (.node 9444726720 (.node 9411470640 (.leaf 9393864480) (.leaf 9428098680)) (.node 9777287520 (.leaf 9486296820) (.leaf 9875305440))) (.node 10388367990 (.node 10242872640 (.leaf 10207058400) (.leaf 10375896960)) (.node 10708457760 (.leaf 10475665200) .empty)))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 45 4 19787367600) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 11348637300 (.node 11174042880 (.node 10941250320 (.leaf 10877761440) (.leaf 11089391040)) (.node 11290439160 (.leaf 11256204960) (.leaf 11307067200))) (.node 12105213120 (.node 11872420560 (.leaf 11639628000) (.leaf 12069398880)) (.node 12250708470 (.leaf 12238237440) .empty)))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 45 4 19787367600) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 10815900480 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 45 4 19787367600) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 9311702400 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 45 4 19787367600) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 6052606560 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 45 4 19787367600) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 13152779640 (.node 12803590800 (.node 12678240960 (.leaf 12570798240) (.leaf 12740101920)) (.node 13036383360 (.leaf 12951731520) (.leaf 13118545440))) (.node 13501968480 (.node 13202663760 (.leaf 13169407680) (.leaf 13210977780)) (.node 13967553600 (.leaf 13526472960) (.leaf 14100577920))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 45 4 19787367600) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 14980885920 (.node 14602442400 (.node 14433138720 (.leaf 14167090080) (.leaf 14540581440)) (.node 14814072000 (.leaf 14665931280) (.leaf 14898723840))) (.node 15073318260 (.node 15031748160 (.leaf 15015120120) (.leaf 15065004240)) (.node 15364308960 (.leaf 15149423520) .empty)))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 45 4 19787367600) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 14113048950 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 45 4 19787367600) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 16464782880 (.node 15975389430 (.node 15829894080 (.leaf 15556020480) (.leaf 15962918400)) (.node 16295479200 (.leaf 16029430560) (.leaf 16402921920))) (.node 16877460600 (.node 16676412480 (.leaf 16528271760) (.leaf 16761064320)) (.node 16927344720 (.leaf 16894088640) .empty)))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 45 4 19787367600) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 17837729910 (.node 17418360960 (.node 17011764000 (.leaf 16993856880) (.leaf 17226649440)) (.node 17692234560 (.leaf 17575838280) (.leaf 17825258880))) (.node 18265262400 (.node 18041423400 (.leaf 17891771040) (.leaf 18157819680)) (.node 18390612240 (.leaf 18327123360) .empty)))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 45 4 19787367600) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 16935658740 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 45 4 19787367600) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 15388813440 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 45 4 19787367600) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 19088989920 (.node 18797999220 (.node 18739801080 (.leaf 18623404800) (.leaf 18789685200)) (.node 18874104480 (.leaf 18856197360) (.leaf 19039980960))) (.node 19687599360 (.node 19438178760 (.leaf 19280701440) (.leaf 19554575040)) (.node 20020160160 (.leaf 19754111520) .empty)))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 45 4 19787367600) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 20685281760 (.node 20602141560 (.node 20401093440 (.leaf 20252952720) (.leaf 20485745280)) (.node 20652025680 (.leaf 20612723040) (.leaf 20660339700))) (.node 20951330400 (.node 20736444960 (.leaf 20718537840) (.leaf 20902321440)) (.node 21300519240 (.leaf 21143041920) .empty)))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 45 4 19787367600) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 20127602880 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 45 4 19787367600) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 22464482040 (.node 21882500640 (.node 21616452000 (.leaf 21549939840) (.leaf 21718176480)) (.node 22263433920 (.leaf 22115293200) (.leaf 22348085760))) (.node 22547622240 (.node 22514366160 (.leaf 22475063520) (.leaf 22522680180)) (.node 22598785440 (.leaf 22580878320) .empty)))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 45 4 19787367600) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 23744841120 (.node 23412280320 (.node 23207627520 (.leaf 23162859720) (.leaf 23279256000)) (.node 23482949490 (.leaf 23478792480) (.leaf 23580516960))) (.node 24337404000 (.node 24125774400 (.leaf 23977633680) (.leaf 24210426240)) (.node 24385020660 (.leaf 24376706640) .empty)))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 45 4 19787367600) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 22813670880 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 45 4 19787367600) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 21416915520 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 45 4 19787367600) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 18538752960 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 45 4 19787367600) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 12338005680 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 45 4 19787367600) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 25341132960 (.node 24676011360 (.node 24461125920 (.leaf 24443218800) (.leaf 24553488960)) (.node 25069968000 (.leaf 25025200200) (.leaf 25141596480))) (.node 25988114880 (.node 25442857440 (.leaf 25345289970) (.leaf 25607181600)) (.node 26199744480 (.leaf 26072766720) (.leaf 26247361140))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 45 4 19787367600) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 27203473440 (.node 26538351840 (.node 26323466400 (.leaf 26305559280) (.leaf 26415829440)) (.node 26932308480 (.leaf 26887540680) (.leaf 27003936960))) (.node 27850455360 (.node 27305197920 (.leaf 27207630450) (.leaf 27469522080)) (.node 27935107200 (.leaf 27880332480) .empty)))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 45 4 19787367600) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 26272303200 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 45 4 19787367600) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 28794648960 (.node 28185806880 (.node 28134643680 (.leaf 28109701620) (.leaf 28167899760)) (.node 28517088600 (.leaf 28400692320) (.leaf 28749881160))) (.node 29132326080 (.node 29065813920 (.leaf 28866277440) (.leaf 29069970930)) (.node 29742672960 (.leaf 29331862560) .empty)))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 45 4 19787367600) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 30612221640 (.node 30030240240 (.node 29972042100 (.leaf 29924425440) (.leaf 29996984160)) (.node 30136055040 (.leaf 30066996960) (.leaf 30263032800))) (.node 30932311410 (.node 30728617920 (.leaf 30656989440) (.leaf 30928154400)) (.node 31194203040 (.leaf 30994666560) .empty)))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 45 4 19787367600) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 29797447680 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 45 4 19787367600) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 28062084960 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 45 4 19787367600) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 31998395520 (.node 31834382580 (.node 31659788160 (.leaf 31605013440) (.leaf 31786765920)) (.node 31892580720 (.leaf 31859324640) (.leaf 31929337440))) (.node 32590958400 (.node 32474562120 (.leaf 32125373280) (.leaf 32519329920)) (.node 32857007040 (.leaf 32790494880) .empty)))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 45 4 19787367600) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 68208220080 (.node 33649106400 (.node 33467353920 (.leaf 33128172000) (.leaf 33522128640)) (.node 67975427520 (.leaf 33754921200) (.leaf 68017753440))) (.node 68374500480 (.node 68307988320 (.leaf 68229383040) (.leaf 68353715430)) (.node 68476826880 (.leaf 68441012640) .empty)))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 45 4 19787367600) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 33056543520 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 45 4 19787367600) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 69313984740 (.node 69085668960 (.node 68673805200 (.leaf 68661552960) (.leaf 68906597760)) (.node 69272414640 (.leaf 69255786600) (.leaf 69305670720))) (.node 69954164280 (.node 69837768000 (.leaf 69372182880) (.leaf 69880093920)) (.node 70091723520 (.leaf 70070560560) .empty)))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 45 4 19787367600) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 70948009440 (.node 70440289920 (.node 70303353120 (.leaf 70236840960) (.leaf 70419749400)) (.node 70536145680 (.leaf 70523893440) (.leaf 70768938240))) (.node 71176325220 (.node 71118127080 (.leaf 71015424480) (.leaf 71168011200)) (.node 71556851520 (.leaf 71234523360) .empty)))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 45 4 19787367600) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 70216055910 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 45 4 19787367600) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 68577949440 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 45 4 19787367600) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 31265831520 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 45 4 19787367600) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 72631278720 (.node 71954064000 (.node 71816504760 (.leaf 71742434400) (.leaf 71932901040)) (.node 72165693600 (.leaf 72099181440) (.leaf 72398486160))) (.node 73030351680 (.node 72877764960 (.leaf 72810349920) (.leaf 72980467560)) (.node 73063607760 (.leaf 73038665700) .empty)))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 45 4 19787367600) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 74028034080 (.node 73678845240 (.node 73562448960 (.leaf 73419192000) (.leaf 73604774880)) (.node 73816404480 (.leaf 73795241520) (.leaf 73961521920))) (.node 74672690400 (.node 74260826640 (.leaf 74175060960) (.leaf 74493619200)) (.node 74842808040 (.leaf 74740105440) .empty)))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 45 4 19787367600) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 73096863840 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 45 4 19787367600) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 75657582000 (.node 75281532480 (.node 74925948240 (.leaf 74901006180) (.leaf 74959204320)) (.node 75467115360 (.leaf 75424789440) (.leaf 75541185720))) (.node 75890374560 (.node 75823862400 (.leaf 75678744960) (.leaf 75861275490)) (.node 76123167120 (.leaf 76037401440) .empty)))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 45 4 19787367600) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 77177580480 (.node 76763346660 (.node 76602445920 (.leaf 76535030880) (.leaf 76755032640)) (.node 76821544800 (.leaf 76788288720) (.leaf 77143872960))) (.node 77541085440 (.node 77403526200 (.leaf 77287129920) (.leaf 77519922480)) (.node 77723615970 (.leaf 77686202880) .empty)))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 45 4 19787367600) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 76355959680 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 45 4 19787367600) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 74892692160 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 45 4 19787367600) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 79039920960 (.node 78625687140 (.node 78218300160 (.leaf 77985507600) (.leaf 78451092720)) (.node 78683885280 (.leaf 78650629200) (.leaf 79006213440))) (.node 79403425920 (.node 79265866680 (.leaf 79149470400) (.leaf 79382262960)) (.node 79585956450 (.leaf 79548543360) .empty)))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 45 4 19787367600) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 80868553920 (.node 80313433200 (.node 79847848080 (.leaf 79688568960) (.leaf 80080640640)) (.node 80512969680 (.leaf 80488027620) (.leaf 80546225760))) (.node 81128207160 (.node 80902261440 (.leaf 80895414600) (.leaf 81011810880)) (.node 81265766400 (.leaf 81244603440) .empty)))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 45 4 19787367600) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 79615055520 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 45 4 19787367600) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 82375310160 (.node 81710188560 (.node 81477396000 (.leaf 81448296930) (.leaf 81550909440)) (.node 82175773680 (.leaf 81942981120) (.leaf 82350368100))) (.node 82874151360 (.node 82730894400 (.leaf 82408566240) (.leaf 82764601920)) (.node 83106943920 (.leaf 82990547640) .empty)))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 45 4 19787367600) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 84593234880 (.node 83805321600 (.node 83310637410 (.leaf 83273224320) (.leaf 83339736480)) (.node 84237650640 (.leaf 84212708580) (.leaf 84270906720))) (.node 84990447360 (.node 84852888120 (.leaf 84736491840) (.leaf 84969284400)) (.node 86133247200 (.leaf 85202076960) .empty)))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 45 4 19787367600) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 83128106880 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 45 4 19787367600) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 81410883840 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 45 4 19787367600) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 77752715040 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 45 4 19787367600) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 71700108480 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 45 4 19787367600) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 24409962720 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 45 4 19787367600) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (45 * maximumGapScale : ℕ) 21
      (4 * (maximumGapScale / 10) : ℕ) 26305559280 =
      [0, 2095133040, 2095133040, 16993856880, 16993856880, 17459442000, 18157819680, 24443218800, 24443218800, 44230586400, 44230586400, 48420852480, 54706251600, 62853991200, 62853991200, 74028034080, 74028034080, 77519922480, 77752715040, 84503699280, 89392343040] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 45 4 26305559280 = 19787367600 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 45 4 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 45 4 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 45 4 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 45 4 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 45 4 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 45 4 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 45 4 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 45 4 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 45 4 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 45 4 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 45 4 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 45 4 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 45 4 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 45 4 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 45 4 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 45 4 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 45 4 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 45 4 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 45 4 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 45 4 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 45 4 20 phases = true := by
  decide +kernel

theorem exactSample_45_4 :
    ramseyMaxGap ((45 : ℕ) : ℝ) 21 (((4 : ℕ) : ℝ)/10) =
      ((19787367600 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 45 4 (by decide) 19787367600 26305559280 phases ?_ phasesBound witnessGap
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
