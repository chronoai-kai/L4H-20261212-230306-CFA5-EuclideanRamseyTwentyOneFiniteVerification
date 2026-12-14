import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 594914320 (.node 116396280 (.node 77597520 (.node 58198140 (.leaf 13693680) .empty) (.leaf 87297210)) (.node 232792560 (.leaf 155195040) (.leaf 387987600))) (.node 1230474960 (.node 807927120 (.leaf 698377680) (.leaf 1163962800)) (.node 1602160560 (.leaf 1474352880) (.leaf 1629547920))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 55 63 29664423360) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 2764411650 (.node 2627230320 (.node 2353791440 (.leaf 1997115120) (.leaf 2560718160)) (.node 2735312580 (.leaf 2715913200) (.leaf 2754711960))) (.node 3126071520 (.node 2959791120 (.leaf 2793510720) (.leaf 3026303280)) (.node 3259095840 (.leaf 3233230000) (.leaf 3292351920))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 55 63 29664423360) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1939938000 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 55 63 29664423360) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 5393027640 (.node 4888643760 (.node 4552387840 (.node 4374049680 (.leaf 4112668560) .empty) (.leaf 4689107280)) (.node 5021668080 (.leaf 4992107120) (.leaf 5354228880))) (.node 5470625160 (.node 5431826400 (.leaf 5412427020) (.leaf 5441526090)) (.node 5871545680 (.leaf 5819814000) (.leaf 6285399120))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 55 63 29664423360) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 6983776800 (.node 6536098800 (.node 6418423440 (.leaf 6321213360) (.leaf 6518191680)) (.node 6750984240 (.leaf 6584703840) (.leaf 6965869680))) (.node 7395640560 (.node 7180755120 (.leaf 7083545040) (.leaf 7216569360)) (.node 7565758200 (.leaf 7545217680) (.leaf 7610526000))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 55 63 29664423360) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 6311264960 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 55 63 29664423360) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 3491888400 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 55 63 29664423360) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 8339451120 (.node 8089541460 (.node 8031343320 (.node 7837349520 (.leaf 7825411440) .empty) (.leaf 8070142080)) (.node 8118640530 (.leaf 8108940840) (.leaf 8147739600))) (.node 8735847120 (.node 8509861360 (.leaf 8480300400) (.leaf 8613324720)) (.node 9133684560 (.leaf 8923714800) (.leaf 9389299920))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 55 63 29664423360) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 10708457760 (.node 10268738480 (.node 10209616560 (.leaf 10010080080) (.leaf 10242872640)) (.node 10475665200 (.leaf 10375896960) (.leaf 10542177360))) (.node 10824854040 (.node 10766655900 (.leaf 10747256520) (.leaf 10786055280)) (.node 11406835440 (.leaf 11112781680) (.leaf 11562030480))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 55 63 29664423360) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 9877055760 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 55 63 29664423360) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 12803590800 (.node 12271493520 (.node 12027615600 (.node 11938932720 (.leaf 11872420560) .empty) (.leaf 12182810640)) (.node 12544932400 (.leaf 12338005680) (.leaf 12648395760))) (.node 13424370960 (.node 13385572200 (.leaf 13269175920) (.leaf 13414671270)) (.node 13463169720 (.leaf 13443770340) (.leaf 13501968480))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 55 63 29664423360) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 14333370480 (.node 14000809680 (.node 13834529280 (.leaf 13734761040) (.leaf 13967553600)) (.node 14200346160 (.leaf 14167090080) (.leaf 14282508240))) (.node 15474579120 (.node 15076741680 (.leaf 14821126320) (.leaf 15286711440)) (.node 15700564880 (.leaf 15597101520) (.leaf 15730125840))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 55 63 29664423360) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 13668248880 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 55 63 29664423360) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 11665493840 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 55 63 29664423360) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 7630422800 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 55 63 29664423360) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 16385014800 (.node 16140284160 (.node 16101485400 (.node 16091785710 (.leaf 16062686640) .empty) (.leaf 16120884780)) (.node 16179082920 (.leaf 16170129360) (.leaf 16373076720))) (.node 16814785680 (.node 16599900240 (.leaf 16580003440) (.leaf 16665208560)) (.node 17029671120 (.leaf 16993856880) (.leaf 17244556560))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 55 63 29664423360) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 18390612240 (.node 17792002800 (.node 17674327440 (.leaf 17625722400) (.leaf 17692234560)) (.node 17925027120 (.leaf 17851513680) (.leaf 18338880560))) (.node 18778599840 (.node 18739801080 (.leaf 18701002320) (.leaf 18768900150)) (.node 18856197360 (.leaf 18797999220) (.leaf 19011392400))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 55 63 29664423360) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 17459442000 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 55 63 29664423360) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 20951330400 (.node 20097757680 (.node 19658038400 (.node 19521318960 (.leaf 19321782480) .empty) (.leaf 19787367600)) (.node 20537476960 (.leaf 20369349000) (.leaf 20918074320))) (.node 21250635120 (.node 21084354720 (.leaf 20977196240) (.leaf 21184122960)) (.node 21446014590 (.leaf 21416915520) (.leaf 21455714280))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 55 63 29664423360) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 22736073360 (.node 21814032240 (.node 21583195920 (.leaf 21494513040) (.leaf 21649708080)) (.node 22213311120 (.leaf 21856634800) (.leaf 22608265680))) (.node 23402499120 (.node 23046463440 (.leaf 22979951280) (.leaf 23312512080)) (.node 23615511920 (.leaf 23512048560) (.leaf 23822438640))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 55 63 29664423360) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 21475113660 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 55 63 29664423360) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 19218319120 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 55 63 29664423360) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 24590245680 (.node 24152228100 (.node 24123129030 (.node 24094029960 (.leaf 24055231200) .empty) (.leaf 24132828720)) (.node 24443218800 (.leaf 24196732560) (.leaf 24494950480))) (.node 24908803920 (.node 24709267440 (.leaf 24676011360) (.leaf 24875547840)) (.node 25141596480 (.leaf 25041828240) (.leaf 25374389040))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 55 63 29664423360) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 26771144400 (.node 26448816240 (.node 26019045360 (.leaf 25995169200) (.leaf 26233930800)) (.node 26712946260 (.leaf 26663701680) (.leaf 26732345640))) (.node 54207410400 (.node 54007873920 (.leaf 53775081360) (.leaf 54041130000)) (.node 54322828560 (.leaf 54240666480) (.leaf 54344129840))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 55 63 29664423360) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 25891705840 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 55 63 29664423360) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 55906971120 (.node 55223568400 (.node 54706251600 (.leaf 54473459040) (.leaf 54861446640)) (.node 55565793360 (.leaf 55327031760) (.leaf 55780678800))) (.node 56141805720 (.node 56103006960 (.leaf 55995564240) (.leaf 56132106030)) (.node 56180604480 (.leaf 56161205100) (.leaf 56210449680))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 55 63 29664423360) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 57965347440 (.node 57499762320 (.node 56855106000 (.leaf 56640220560) (.leaf 57069991440)) (.node 57732554880 (.leaf 57666042720) (.leaf 57832323120))) (.node 58283905680 (.node 58164883920 (.leaf 57998603520) (.leaf 58198140000)) (.node 58430932560 (.leaf 58379200880) (.leaf 58721923260))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 55 63 29664423360) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 56425335120 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 55 63 29664423360) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 54373690800 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 55 63 29664423360) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 23977633680 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 55 63 29664423360) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 15870975120 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 55 63 29664423360) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 59561639280 (.node 59051712720 (.node 58838319540 (.node 58818920160 (.leaf 58780121400) .empty) (.leaf 58896517680)) (.node 59362102800 (.leaf 59258639440) (.leaf 59471652240))) (.node 60265885680 (.node 59894200080 (.leaf 59827687920) (.leaf 60138078000)) (.node 61060119120 (.leaf 61017516560) (.leaf 61224443280))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 55 63 29664423360) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 61854352560 (.node 61428136770 (.node 61399037700 (.leaf 61379638320) (.leaf 61418437080)) (.node 61623516240 (.leaf 61457235840) (.leaf 61690028400))) (.node 62645703120 (.node 61956077040 (.leaf 61896955120) (.leaf 62336674400)) (.node 63086783760 (.leaf 62776393680) (.leaf 63216112960))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 55 63 29664423360) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 61290955440 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 55 63 29664423360) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 64173149040 (.node 64076152140 (.node 63862758960 (.node 63655832240 (.leaf 63552368880) .empty) (.leaf 64017954000)) (.node 64105251210 (.leaf 64095551520) (.leaf 64134350280))) (.node 64949124240 (.node 64535270800 (.leaf 64483539120) (.leaf 64749587760)) (.node 65082148560 (.leaf 65022637680) (.leaf 65181916800))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 55 63 29664423360) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 66501074640 (.node 66059365680 (.node 65629594800 (.leaf 65414709360) (.leaf 65844480240)) (.node 66294147920 (.leaf 66274251120) (.leaf 66489136560))) (.node 66772665960 (.node 66733867200 (.leaf 66704022000) (.leaf 66753266580)) (.node 66811464720 (.leaf 66782365650) (.leaf 66918907440))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 55 63 29664423360) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 65248428960 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 55 63 29664423360) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 63352832400 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 55 63 29664423360) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 68570341840 (.node 67797409680 (.node 67277049840 (.node 67173586480 (.leaf 67144025520) .empty) (.leaf 67587439920)) (.node 68208220080 (.leaf 68053025040) (.leaf 68540780880))) (.node 68873341680 (.node 68673805200 (.leaf 68591643120) (.leaf 68707061280)) (.node 69039622080 (.leaf 68906597760) (.leaf 69139390320))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 55 63 29664423360) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 69488579160 (.node 69410981640 (.node 69384435120 (.leaf 69372182880) (.leaf 69385876560)) (.node 69449780400 (.leaf 69430381020) (.leaf 69459480090))) (.node 70329218960 (.node 70070560560 (.leaf 69604975440) (.leaf 70225755600)) (.node 70602657840 (.leaf 70536145680) (.leaf 70846535760))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 55 63 29664423360) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 69205902480 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 55 63 29664423360) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 72126894840 (.node 71761369680 (.node 71583712200 (.node 71467315920 (.leaf 71312120880) .empty) (.leaf 71725974320)) (.node 72088096080 (.leaf 72049297320) (.leaf 72107495460))) (.node 72398486160 (.node 72165693600 (.leaf 72136594530) (.leaf 72331974000)) (.node 72605412880 (.leaf 72498254400) (.leaf 72631278720))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 55 63 29664423360) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 74765210520 (.node 74364290000 (.node 73484851440 (.leaf 72864071280) (.leaf 74260826640)) (.node 74534700240 (.leaf 74393850960) (.leaf 74726411760))) (.node 75036801840 (.node 74804009280 (.leaf 74784609900) (.leaf 74842808040)) (.node 75243728560 (.leaf 75191996880) (.leaf 75263625360))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 55 63 29664423360) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 72664534800 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 55 63 29664423360) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 71001730800 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 55 63 29664423360) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 67003176240 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 55 63 29664423360) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 76123167120 (.node 75790606320 (.node 75683447840 (.node 75657582000 (.leaf 75478510800) .empty) (.leaf 75693396240)) (.node 75908281680 (.leaf 75890374560) (.leaf 75956886720))) (.node 76455727920 (.node 76338052560 (.leaf 76289447520) (.leaf 76355959680)) (.node 76562886400 (.leaf 76552938000) (.leaf 76588752240))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 55 63 29664423360) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 77461724340 (.node 77209532400 (.node 77002605680 (.leaf 76917400560) (.leaf 77054337360)) (.node 77432625270 (.leaf 77403526200) (.leaf 77442324960))) (.node 77882044240 (.node 77519922480 (.leaf 77481123720) (.leaf 77852483280)) (.node 78185044080 (.leaf 77985507600) (.leaf 78500101680))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 55 63 29664423360) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 76767823440 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 55 63 29664423360) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 80109739710 (.node 79748079840 (.node 79615055520 (.node 79581799440 (.leaf 79382262960) .empty) (.leaf 79640921360)) (.node 79914360240 (.leaf 79847848080) (.leaf 80080640640))) (.node 80197036920 (.node 80138838780 (.leaf 80119439400) (.leaf 80158238160)) (.node 80313433200 (.leaf 80246921040) (.leaf 80520359920))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 55 63 29664423360) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 82718956320 (.node 81710188560 (.node 81399798480 (.leaf 81244603440) (.leaf 81643676400)) (.node 82175773680 (.leaf 82066224240) (.leaf 82641358800))) (.node 82815953220 (.node 82786854150 (.leaf 82757755080) (.leaf 82796553840)) (.node 82861899120 (.leaf 82860457680) (.leaf 82874151360))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 55 63 29664423360) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 80934213360 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 55 63 29664423360) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 78761482800 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 55 63 29664423360) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 83805321600 (.node 83572529040 (.node 83372992560 (.node 83339736480 (.leaf 83106943920) .empty) (.leaf 83539272960)) (.node 83675992400 (.leaf 83654691120) (.leaf 83705553360))) (.node 84448924560 (.node 84193309200 (.leaf 84038114160) (.leaf 84387303000)) (.node 84658894320 (.leaf 84555430960) (.leaf 84969284400))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 55 63 29664423360) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 85512467040 (.node 85434869520 (.node 85238833680 (.leaf 85112541360) (.leaf 85327426800)) (.node 85473668280 (.leaf 85463968590) (.leaf 85493067660))) (.node 85952186320 (.node 85745259600 (.leaf 85542312240) (.leaf 85757197680)) (.node 86186968560 (.leaf 85972083120) (.leaf 86401854000))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 55 63 29664423360) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 85102308720 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 55 63 29664423360) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 87711063440 (.node 87164185680 (.node 86997905280 (.leaf 86831624880) (.leaf 87064417440)) (.node 87330466080 (.leaf 87297210000) (.leaf 87496746480))) (.node 88141083030 (.node 88073185200 (.leaf 87762795120) (.leaf 88111983960)) (.node 88170182100 (.leaf 88150782720) (.leaf 88228380240))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 55 63 29664423360) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 89909659840 (.node 89159550480 (.node 88693965360 (.leaf 88590502000) (.leaf 88893501840)) (.node 89597748240 (.leaf 89469940560) (.leaf 89600631120))) (.node 90622818000 (.node 90391981680 (.leaf 90349379120) (.leaf 90556305840)) (.node 90750299640 (.leaf 90730900260) (.leaf 90789098400))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 55 63 29664423360) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 88383575280 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 55 63 29664423360) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 86616739440 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 55 63 29664423360) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 83040431760 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 55 63 29664423360) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 75328933680 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 55 63 29664423360) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 58741322640 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 55 63 29664423360) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (55 * maximumGapScale : ℕ) 21
      (63 * (maximumGapScale / 10) : ℕ) 79581799440 =
      [0, 3658168800, 4655851200, 5986094400, 13368944160, 16361991360, 18822941280, 33788177280, 38244492000, 38776589280, 42235221600, 42235221600, 71899644960, 87197441760, 89192806560, 89525367360, 93649121280, 96110071200, 107483650560, 108481332960, 115731158400] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 55 63 79581799440 = 29664423360 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 55 63 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 55 63 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 55 63 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 55 63 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 55 63 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 55 63 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 55 63 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 55 63 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 55 63 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 55 63 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 55 63 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 55 63 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 55 63 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 55 63 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 55 63 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 55 63 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 55 63 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 55 63 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 55 63 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 55 63 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 55 63 20 phases = true := by
  decide +kernel

theorem exactSample_55_63 :
    ramseyMaxGap ((55 : ℕ) : ℝ) 21 (((63 : ℕ) : ℝ)/10) =
      ((29664423360 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 55 63 (by decide) 29664423360 79581799440 phases ?_ phasesBound witnessGap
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
