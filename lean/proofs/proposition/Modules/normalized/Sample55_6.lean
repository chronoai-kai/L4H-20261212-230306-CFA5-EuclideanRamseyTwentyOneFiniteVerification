import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 794233440 (.node 416576160 (.node 214885440 (.node 133024320 (.leaf 0) .empty) (.leaf 266048640)) (.node 517316800 (.leaf 465585120) (.leaf 775975200))) (.node 1658646990 (.node 1540012320 (.leaf 1280359080) (.leaf 1655413760)) (.node 1683269280 (.leaf 1662804000) (.leaf 1784742960))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 55 6 29099070000) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 2793510720 (.node 2095133040 (.node 2017535520 (.leaf 1914072160) (.leaf 2036934900)) (.node 2294669520 (.leaf 2172730560) (.leaf 2327925600))) (.node 3259095840 (.node 3008396160 (.leaf 2926535040) (.leaf 3059559360)) (.node 3317293980 (.leaf 3310827520) (.leaf 3569485920))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 55 6 29099070000) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1862340480 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 55 6 29099070000) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 4830445620 (.node 4578253680 (.node 4456314720 (.node 4361797440 (.leaf 4073869800) .empty) (.leaf 4476780000)) (.node 4707582880 (.leaf 4655851200) (.leaf 4811046240))) (.node 5088180240 (.node 4888643760 (.leaf 4836912080) (.leaf 4966241280)) (.node 5532246720 (.leaf 5121436320) (.leaf 5587021440))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 55 6 29099070000) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 6867380520 (.node 6110804700 (.node 5853070080 (.leaf 5801906880) (.leaf 6052606560)) (.node 6381254880 (.leaf 6362996640) (.leaf 6489092610))) (.node 7371764400 (.node 7249825440 (.leaf 7155308160) (.leaf 7270290720)) (.node 7501093600 (.leaf 7449361920) (.leaf 7604556960))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 55 6 29099070000) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 5720045760 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 55 6 29099070000) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 3587744160 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 55 6 29099070000) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 8646580800 (.node 8325757440 (.node 7881690960 (.node 7759752000 (.leaf 7682154480) .empty) (.leaf 7914947040)) (.node 8513556480 (.leaf 8380532160) (.leaf 8595417600))) (.node 9156507360 (.node 8846117280 (.leaf 8779605120) (.leaf 8904315420)) (.node 9311702400 (.leaf 9282603330) (.leaf 9411470640))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 55 6 29099070000) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 10475665200 (.node 10242872640 (.node 10063801440 (.leaf 10043336160) (.leaf 10165275120)) (.node 10398067680 (.leaf 10294604320) (.leaf 10423933520))) (.node 11100529440 (.node 10708457760 (.leaf 10553262720) (.leaf 10941250320)) (.node 11174042880 (.leaf 11119268160) (.leaf 11388928320))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 55 6 29099070000) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 9660891240 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 55 6 29099070000) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 12454401960 (.node 11950018080 (.node 11639628000 (.node 11573115840 (.leaf 11532185280) .empty) (.leaf 11697826140)) (.node 12105213120 (.leaf 12076114050) (.leaf 12204981360))) (.node 13036383360 (.node 12857312160 (.leaf 12836846880) (.leaf 12958785840)) (.node 13088115040 (.leaf 13063770720) (.leaf 13191578400))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 55 6 29099070000) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 14233602240 (.node 13734761040 (.node 13501968480 (.leaf 13346773440) (.leaf 13605431840)) (.node 13912778880 (.leaf 13894040160) (.leaf 13967553600))) (.node 14433138720 (.node 14325696000 (.leaf 14239144920) (.leaf 14366626560)) (.node 14743528800 (.leaf 14491336860) (.leaf 14869624770))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 55 6 29099070000) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 13269175920 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 55 6 29099070000) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 11440091520 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 55 6 29099070000) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 7630422800 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 55 6 29099070000) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 16140284160 (.node 15829894080 (.node 15630357600 (.node 15247912680 (.leaf 14998492080) .empty) (.leaf 15650822880)) (.node 15881625760 (.leaf 15857281440) (.leaf 16062686640))) (.node 16761064320 (.node 16398942560 (.leaf 16295479200) (.leaf 16528271760)) (.node 17027112960 (.leaf 16877460600) (.leaf 17032655640))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 55 6 29099070000) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 17839261440 (.node 17537039520 (.node 17226649440 (.leaf 17160137280) (.leaf 17284847580)) (.node 17692234560 (.leaf 17663135490) (.leaf 17792002800))) (.node 18556892640 (.node 18423868320 (.leaf 18041423400) (.leaf 18444333600)) (.node 18650792160 (.leaf 18623404800) (.leaf 18856197360))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 55 6 29099070000) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 17119206720 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 55 6 29099070000) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 20020160160 (.node 19554575040 (.node 19192453280 (.node 19088989920 (.leaf 19063124080) .empty) (.leaf 19321782480)) (.node 19912717440 (.leaf 19826166360) (.leaf 19953648000))) (.node 20585513520 (.node 20330550240 (.leaf 20078358300) (.leaf 20485745280)) (.node 20632772160 (.leaf 20595294720) (.leaf 20834934120))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 55 6 29099070000) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 21882500640 (.node 21444302880 (.node 21350403360 (.leaf 21237844320) (.leaf 21381101280)) (.node 21727305600 (.leaf 21649708080) (.leaf 21856634800))) (.node 22619677080 (.node 22115293200 (.leaf 21985964000) (.leaf 22493581110)) (.node 22747158720 (.leaf 22706228160) (.leaf 22813670880))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 55 6 29099070000) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 21217379040 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 55 6 29099070000) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 18933794880 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 55 6 29099070000) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 24443218800 (.node 23628444840 (.node 23379024240 (.node 23279256000 (.leaf 23124060960) .empty) (.leaf 23388805440)) (.node 24143914080 (.leaf 24010889760) (.leaf 24174612000))) (.node 24676011360 (.node 24577993440 (.leaf 24520816320) (.leaf 24650145520)) (.node 24831206400 (.leaf 24779474720) (.leaf 24908803920))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 55 6 29099070000) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 26172534960 (.node 25607181600 (.node 25499738880 (.leaf 25413187800) (.leaf 25540669440)) (.node 25917571680 (.leaf 25665379740) (.leaf 26072766720))) (.node 26804400480 (.node 26182316160 (.leaf 26176230080) (.leaf 26421955560)) (.node 26968122720 (.leaf 26937424800) (.leaf 27070449120))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 55 6 29099070000) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 25287091830 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 55 6 29099070000) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 28080602550 (.node 27624717120 (.node 27469522080 (.leaf 27371504160) (.leaf 27572985440)) (.node 27831643840 (.leaf 27702314640) (.leaf 27935107200))) (.node 28334180160 (.node 28206698520 (.leaf 28126818720) (.leaf 28293249600)) (.node 28458890460 (.leaf 28400692320) (.leaf 28711082400))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 55 6 29099070000) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 30107837760 (.node 29681051400 (.node 28975826880 (.leaf 28969740800) (.leaf 29331862560)) (.node 29761633440 (.leaf 29730935520) (.leaf 29863959840))) (.node 30495825360 (.node 30366496160 (.leaf 30263032800) (.leaf 30418227840)) (.node 30728617920 (.leaf 30625154560) (.leaf 30874113270))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 55 6 29099070000) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 28866277440 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 55 6 29099070000) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 27314327040 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 55 6 29099070000) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 22871869020 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 55 6 29099070000) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 14898723840 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 55 6 29099070000) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 31659788160 (.node 31230017280 (.node 31127690880 (.node 31086760320 (.leaf 31000209240) .empty) (.leaf 31194203040)) (.node 31316725440 (.leaf 31252401180) (.leaf 31504593120))) (.node 32555144160 (.node 32125373280 (.leaf 31763251520) (.leaf 32524446240)) (.node 32901348480 (.leaf 32657470560) (.leaf 33056543520))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 55 6 29099070000) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 33713840160 (.node 33418665280 (.node 33289336080 (.leaf 33211738560) (.leaf 33366933600)) (.node 33667623990 (.leaf 33522128640) (.leaf 33677323680))) (.node 34045911900 (.node 33921201600 (.leaf 33793719960) (.leaf 34023528000)) (.node 34298103840 (.leaf 34110236160) (.leaf 34453298880))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 55 6 29099070000) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 33160006880 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 55 6 29099070000) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 35953517600 (.node 35578462920 (.node 35348654880 (.node 35326270980 (.leaf 35317956960) .empty) (.leaf 35450981280)) (.node 35694859200 (.leaf 35658342720) (.leaf 35850054240))) (.node 72664534800 (.node 36082846800 (.leaf 36005249280) (.leaf 72631278720)) (.node 72864071280 (.leaf 72786473760) (.leaf 72922269420))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 55 6 29099070000) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 73329656400 (.node 73296400320 (.node 73096863840 (.leaf 73045132160) (.leaf 73174461360)) (.node 73303790560 (.leaf 73300557330) (.leaf 73315962720))) (.node 73678845240 (.node 73429424640 (.leaf 73419192000) (.leaf 73562448960)) (.node 74183229120 (.leaf 74164970880) (.leaf 74441887520))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 55 6 29099070000) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 72941668800 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 55 6 29099070000) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 34918884000 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 55 6 29099070000) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 75715780140 (.node 75424789440 (.node 74826180000 (.node 74744318880 (.leaf 74542628160) .empty) (.leaf 74959204320)) (.node 75579984480 (.leaf 75458045520) (.leaf 75657582000))) (.node 76045569600 (.node 75890374560 (.leaf 75838642880) (.leaf 75967972080)) (.node 76094068050 (.leaf 76089911040) (.leaf 76097301280))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 55 6 29099070000) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 77537829600 (.node 76355959680 (.node 76212702720 (.leaf 76123167120) (.leaf 76222935360)) (.node 76976739840 (.leaf 76472355960) (.leaf 77287129920))) (.node 78251556240 (.node 77752715040 (.leaf 77619690720) (.leaf 78218300160)) (.node 78373495200 (.leaf 78257098920) (.leaf 78487849440))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 55 6 29099070000) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 76109473440 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 55 6 29099070000) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 78916677840 (.node 78883421760 (.node 78761482800 (.node 78683885280 (.leaf 78632153600) .empty) (.leaf 78839080320)) (.node 78890812000 (.leaf 78887578770) (.leaf 78902984160))) (.node 79265866680 (.node 79016446080 (.leaf 79006213440) (.leaf 79149470400)) (.node 80331340320 (.leaf 80080640640) (.leaf 80413201440))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 55 6 29099070000) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 81281360160 (.node 81011810880 (.node 80847486720 (.leaf 80546225760) (.leaf 80895414600)) (.node 81050609640 (.leaf 81045066960) (.leaf 81167005920))) (.node 81554993520 (.node 81425664320 (.leaf 81302801580) (.leaf 81477396000)) (.node 81676932480 (.leaf 81632591040) (.leaf 81681089490))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 55 6 29099070000) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 80474597280 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 55 6 29099070000) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 78509290860 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 55 6 29099070000) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 74493619200 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 55 6 29099070000) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 83081078080 (.node 81942981120 (.node 81799724160 (.node 81710188560 (.leaf 81696494880) .empty) (.leaf 81809956800)) (.node 82574846640 (.leaf 82059377400) (.leaf 82874151360))) (.node 83640997440 (.node 83268108000 (.leaf 83206712160) (.leaf 83339736480)) (.node 83844120360 (.leaf 83805321600) (.leaf 84096312300))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 55 6 29099070000) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 84603467520 (.node 84477833440 (.node 84348504240 (.leaf 84270906720) (.leaf 84426101760)) (.node 84581296800 (.leaf 84503699280) (.leaf 84593234880))) (.node 85368357360 (.node 84852888120 (.leaf 84736491840) (.leaf 85226581440)) (.node 85874588800 (.leaf 85667662080) (.leaf 86000222880))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 55 6 29099070000) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 84219175040 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 55 6 29099070000) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 87142014960 (.node 86637631080 (.node 86511535110 (.node 86434508160 (.leaf 86133247200) .empty) (.leaf 86598832320)) (.node 87012685760 (.leaf 86889823020) (.leaf 87064417440))) (.node 87374807520 (.node 87271344160 (.leaf 87219612480) (.leaf 87297210000)) (.node 87396978240 (.leaf 87386745600) (.leaf 87530002560))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 55 6 29099070000) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 88926757920 (.node 88461172800 (.node 88161868080 (.leaf 88020092160) (.leaf 88379010720)) (.node 88793733600 (.leaf 88668099520) (.leaf 88855129440))) (.node 89431141800 (.node 89305045830 (.leaf 89228018880) (.leaf 89392343040)) (.node 89857928160 (.leaf 89683333740) (.leaf 89935525680))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 55 6 29099070000) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 87646398840 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 55 6 29099070000) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 86061618720 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 55 6 29099070000) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 90955378800 (.node 90190488960 (.node 90168318240 (.node 90090720720 (.leaf 90064854880) .empty) (.leaf 90180256320)) (.node 90323513280 (.leaf 90194184080) (.leaf 90439909560))) (.node 91720268640 (.node 91587244320 (.leaf 91172521440) (.leaf 91648640160)) (.node 92098556550 (.leaf 91965313440) (.leaf 92224652520))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 55 6 29099070000) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 93699005400 (.node 92884231440 (.node 92729036400 (.leaf 92651438880) (.leaf 92858365600)) (.node 92987694800 (.leaf 92961828960) (.leaf 93117024000))) (.node 94442150880 (.node 93966032160 (.leaf 93748889520) (.leaf 94380755040)) (.node 94758824160 (.leaf 94513779360) (.leaf 94892067270))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 55 6 29099070000) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 92476844460 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 55 6 29099070000) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 95910534720 (.node 95651876320 (.node 95444949600 (.leaf 95270355180) (.leaf 95522547120)) (.node 95755339680 (.leaf 95677742160) (.leaf 95781205520))) (.node 97235661600 (.node 96759542880 (.leaf 96542400240) (.leaf 97174265760)) (.node 97685577990 (.leaf 97307290080) (.leaf 97811673960))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 55 6 29099070000) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 98962703840 (.node 98471252880 (.node 98316057840 (.leaf 98238460320) (.leaf 98445387040)) (.node 98704045440 (.leaf 98548850400) (.leaf 98936838000))) (.node 99596416920 (.node 99335910960 (.leaf 99169630560) (.leaf 99344224980)) (.node 100029172320 (.leaf 99967776480) (.leaf 100100800800))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 55 6 29099070000) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 98063865900 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 55 6 29099070000) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 95018163240 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 55 6 29099070000) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 90013123200 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 55 6 29099070000) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 81684322720 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 55 6 29099070000) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 30920329440 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 55 6 29099070000) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (55 * maximumGapScale : ℕ) 21
      (6 * (maximumGapScale / 10) : ℕ) 36082846800 =
      [0, 0, 6052606560, 6052606560, 7216569360, 7216569360, 11639628000, 40738698000, 40738698000, 50283192960, 50283192960, 63086783760, 63086783760, 74260826640, 74260826640, 89392343040, 89392343040, 90556305840, 90556305840, 117327450240, 117327450240] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 55 6 36082846800 = 29099070000 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 55 6 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 55 6 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 55 6 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 55 6 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 55 6 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 55 6 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 55 6 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 55 6 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 55 6 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 55 6 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 55 6 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 55 6 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 55 6 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 55 6 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 55 6 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 55 6 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 55 6 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 55 6 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 55 6 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 55 6 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 55 6 20 phases = true := by
  decide +kernel

theorem exactSample_55_6 :
    ramseyMaxGap ((55 : ℕ) : ℝ) 21 (((6 : ℕ) : ℝ)/10) =
      ((29099070000 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 55 6 (by decide) 29099070000 36082846800 phases ?_ phasesBound witnessGap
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
