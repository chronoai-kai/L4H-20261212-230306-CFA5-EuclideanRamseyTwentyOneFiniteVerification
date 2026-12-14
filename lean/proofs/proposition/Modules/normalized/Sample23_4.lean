import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 399072960 (.node 250699680 (.node 155195040 (.node 116396280 (.leaf 0) .empty) (.leaf 171531360)) (.node 336255920 (.leaf 310390080) (.leaf 349188840))) (.node 598609440 (.node 498841200 (.leaf 465585120) (.leaf 517316800)) (.node 634888800 (.leaf 629909280) (.leaf 644656320))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 23 4 10501531040) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 1205043840 (.node 1076665590 (.node 1038612960 (.node 931170240 (.leaf 879438560) .empty) (.leaf 1058148000)) (.node 1130706720 (.leaf 1086365280) (.leaf 1163962800))) (.node 1432569600 (.node 1330243200 (.leaf 1241560320) (.leaf 1396755360)) (.node 1474352880 (.leaf 1454953500) (.leaf 1529779680))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 23 4 10501531040) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 698377680 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 23 4 10501531040) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 2198596400 (.node 1833241410 (.node 1777688640 (.node 1729316160 (.leaf 1707145440) .empty) (.leaf 1823541720)) (.node 2017535520 (.leaf 1862340480) (.leaf 2033871840))) (.node 2327925600 (.node 2211529320 (.leaf 2200947840) (.leaf 2261413440)) (.node 2379657280 (.leaf 2361181680) (.leaf 2460949920))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 23 4 10501531040) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 2939006070 (.node 2741779040 (.node 2506996800 (.leaf 2497229280) (.leaf 2560718160)) (.node 2900953440 (.leaf 2793510720) (.leaf 2920488480))) (.node 3067384320 (.node 2989546560 (.leaf 2948705760) (.leaf 3026303280)) (.node 3192583680 (.leaf 3103900800) (.leaf 3259095840))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 23 4 10501531040) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 2492249760 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 23 4 10501531040) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 1655413760 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 23 4 10501531040) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 3666482820 (.node 3517754240 (.node 3336693360 (.node 3317293980 (.leaf 3310827520) .empty) (.leaf 3392120160)) (.node 3591656640 (.leaf 3569485920) (.leaf 3640029120))) (.node 3779455680 (.node 3688866720 (.leaf 3685882200) (.leaf 3724680960)) (.node 4035071040 (.leaf 3879876000) (.leaf 4060936880))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 23 4 10501531040) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 4423058640 (.node 4323290400 (.node 4223522160 (.node 4190266080 (.leaf 4073869800) .empty) (.leaf 4241997760)) (.node 4359569760 (.leaf 4354590240) (.leaf 4369337280))) (.node 4782828960 (.node 4655851200 (.leaf 4604119520) (.leaf 4763293920)) (.node 4811046240 (.leaf 4801346550) (.leaf 4851887040))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 23 4 10501531040) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 4063288320 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 23 4 10501531040) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 5276631360 (.node 5160235080 (.node 5121436320 (.node 5054924160 (.leaf 4966241280) .empty) (.leaf 5157250560)) (.node 5179634460 (.leaf 5173168000) (.leaf 5254460640))) (.node 5502369600 (.node 5453997120 (.leaf 5431826400) (.leaf 5470625160)) (.node 5548222680 (.leaf 5528823300) (.leaf 5551207200))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 23 4 10501531040) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 6085862640 (.node 5897411520 (.node 5742216480 (.leaf 5641796160) (.leaf 5807561760)) (.node 5936210280 (.leaf 5925628800) (.leaf 6052606560))) (.node 6285399120 (.node 6185630880 (.leaf 6104338240) (.leaf 6216930720)) (.node 6466460000 (.leaf 6385167360) (.leaf 6518191680))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 23 4 10501531040) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 5587021440 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 23 4 10501531040) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 4888643760 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 23 4 10501531040) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 3294910080 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 23 4 10501531040) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 6983776800 (.node 6750984240 (.node 6663687030 (.node 6645169440 (.leaf 6634587960) .empty) (.leaf 6673386720)) (.node 6917264640 (.leaf 6828581760) (.leaf 6929002080))) (.node 7041974940 (.node 7022575560 (.leaf 7019591040) (.leaf 7035508480)) (.node 7116801120 (.leaf 7068428640) (.leaf 7138971840))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 23 4 10501531040) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 7604556960 (.node 7413547680 (.node 7391163780 (.node 7364710080 (.leaf 7316337600) .empty) (.leaf 7410563160)) (.node 7504136640 (.leaf 7449361920) (.leaf 7515874080))) (.node 7787969280 (.node 7759752000 (.leaf 7669902240) (.leaf 7769451690)) (.node 7807504320 (.leaf 7798550760) (.leaf 7914947040))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 23 4 10501531040) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 7294166880 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 23 4 10501531040) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 16628040000 (.node 16377641280 (.node 16324578270 (.node 8147739600 (.leaf 8047971360) .empty) (.leaf 16334277960)) (.node 16428503520 (.leaf 16380131040) (.leaf 16502405920))) (.node 16761064320 (.node 16702866180 (.leaf 16683466800) (.leaf 16725250080)) (.node 16827576480 (.leaf 16803390240) (.leaf 16952775840))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 23 4 10501531040) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 17459442000 (.node 17079622560 (.node 17052055020 (.leaf 17027112960) (.leaf 17071454400)) (.node 17119206720 (.leaf 17099671680) (.leaf 17226649440))) (.node 17640502880 (.node 17522930880 (.leaf 17513163360) (.leaf 17559210240)) (.node 17692234560 (.leaf 17658978480) (.leaf 17758746720))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 23 4 10501531040) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 16993856880 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 23 4 10501531040) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 7966678720 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 23 4 10501531040) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 18239981760 (.node 18157819680 (.node 17907120000 (.node 17858514960 (.leaf 17847429600) .empty) (.leaf 18002624640)) (.node 18186918750 (.leaf 18183685520) (.leaf 18196618440))) (.node 18545807280 (.node 18364746400 (.leaf 18242471520) (.leaf 18490380480)) (.node 18623404800 (.leaf 18565206660) (.leaf 18665730720))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 23 4 10501531040) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 18962012160 (.node 18889453440 (.node 18815116320 (.leaf 18726868160) (.leaf 18856197360)) (.node 18933794880 (.leaf 18914395500) (.leaf 18941963040))) (.node 19375503840 (.node 19088989920 (.leaf 18981547200) (.leaf 19321782480)) (.node 19502843360 (.leaf 19385271360) (.leaf 19521318960))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 23 4 10501531040) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 18689916960 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 23 4 10501531040) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 20020160160 (.node 19720855440 (.node 19670971320 (.node 19621087200 (.leaf 19554575040) .empty) (.leaf 19709770080)) (.node 19864965120 (.leaf 19769460480) (.leaf 19897637760))) (.node 20102322240 (.node 20049259230 (.leaf 20046026000) (.leaf 20058958920)) (.node 20163417120 (.leaf 20104812000) (.leaf 20227086880))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 23 4 10501531040) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 20718537840 (.node 20485745280 (.node 20408147760 (.leaf 20352720960) (.leaf 20427547140)) (.node 20552257440 (.leaf 20528071200) (.leaf 20589208640))) (.node 20843887680 (.node 20776735980 (.leaf 20751793920) (.leaf 20796135360)) (.node 21155023890 (.leaf 20951330400) (.leaf 21158257120))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 23 4 10501531040) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 20252952720 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 23 4 10501531040) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 19527187680 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 23 4 10501531040) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 17808630840 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 23 4 10501531040) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 6625634400 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 23 4 10501531040) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 21572110560 (.node 21389528160 (.node 21365183840 (.node 21247611840 (.leaf 21237844320) .empty) (.leaf 21383659440)) (.node 21483427680 (.leaf 21416915520) (.leaf 21533311800))) (.node 21682964160 (.node 21631800960 (.leaf 21583195920) (.leaf 21670871040)) (.node 21759978240 (.leaf 21727305600) (.leaf 21882500640))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 23 4 10501531040) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 22289887620 (.node 22089427360 (.node 21967152480 (.node 21964662720 (.leaf 21911599710) .empty) (.leaf 22025757600)) (.node 22215061440 (.leaf 22115293200) (.leaf 22270488240))) (.node 22451549120 (.node 22390411680 (.leaf 22348085760) (.leaf 22414597920)) (.node 22614134400 (.leaf 22580878320) (.leaf 22639076460))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 23 4 10501531040) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 21908366480 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 23 4 10501531040) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 23109952320 (.node 23017364370 (.node 22813670880 (.node 22715652960 (.leaf 22676734080) .empty) (.leaf 23007664680)) (.node 23046463440 (.leaf 23020597600) (.leaf 23100184800))) (.node 23345768160 (.node 23251868640 (.leaf 23124060960) (.leaf 23279256000)) (.node 23434451040 (.leaf 23395652280) (.leaf 23445536400))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 23 4 10501531040) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 23977633680 (.node 23744841120 (.node 23545304640 (.leaf 23533211520) (.leaf 23589646080)) (.node 23888098080 (.leaf 23829492960) (.leaf 23951767840))) (.node 24210426240 (.node 24132828720 (.leaf 24077401920) (.leaf 24152228100)) (.node 24276938400 (.leaf 24252752160) (.leaf 24282054720))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 23 4 10501531040) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 23494141440 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 23 4 10501531040) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 22658475840 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 23 4 10501531040) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 24879704850 (.node 24539074560 (.node 24501416940 (.node 24476474880 (.leaf 24443218800) .empty) (.leaf 24520816320)) (.node 24676011360 (.leaf 24577993440) (.leaf 24870005160))) (.node 24972292800 (.node 24908803920 (.leaf 24882938080) (.leaf 24962525280)) (.node 25114209120 (.leaf 24986401440) (.leaf 25141596480))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 23 4 10501531040) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 25533668160 (.node 25395552000 (.node 25307876880 (.node 25296791520 (.leaf 25257992760) .empty) (.leaf 25356481920)) (.node 25451986560 (.leaf 25407645120) (.leaf 25507413360))) (.node 25826280480 (.node 25750438560 (.leaf 25607181600) (.leaf 25814108320)) (.node 25995169200 (.leaf 25839974160) (.leaf 26014568580))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 23 4 10501531040) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 25208108640 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 23 4 10501531040) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 26401415040 (.node 26305559280 (.node 26144395200 (.node 26139278880 (.leaf 26115092640) .empty) (.leaf 26176230080)) (.node 26363757420 (.leaf 26338815360) (.leaf 26383156800))) (.node 26742045330 (.node 26693546880 (.leaf 26538351840) (.leaf 26732345640)) (.node 26848741920 (.leaf 26834633280) (.leaf 26887540680))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 23 4 10501531040) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 27369753840 (.node 27218822400 (.node 27120333240 (.leaf 27107400320) (.leaf 27170217360)) (.node 27269985600 (.leaf 27257892480) (.leaf 27314327040))) (.node 27676448800 (.node 27469522080 (.leaf 27396008640) (.leaf 27612779040)) (.node 27702314640 (.leaf 27688620960) (.leaf 27847809990))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 23 4 10501531040) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 27003936960 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 23 4 10501531040) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 26072766720 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 23 4 10501531040) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 24313889600 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 23 4 10501531040) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 28245497280 (.node 28038570560 (.node 28001619360 (.node 27977433120 (.leaf 27935107200) .empty) (.leaf 28006735680)) (.node 28201155840 (.leaf 28167899760) (.leaf 28226097900))) (.node 28555887360 (.node 28351683360 (.leaf 28263755520) (.leaf 28400692320)) (.node 28604385810 (.leaf 28594686120) (.leaf 28696973760))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 23 4 10501531040) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 29176667520 (.node 29032557840 (.node 28975826880 (.node 28969740800 (.leaf 28866277440) .empty) (.leaf 28982673720)) (.node 29120232960 (.leaf 29081162880) (.leaf 29132326080))) (.node 29538789280 (.node 29331862560 (.leaf 29232094320) (.leaf 29475119520)) (.node 29564655120 (.leaf 29550961440) (.leaf 29710150470))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 23 4 10501531040) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 28711082400 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 23 4 10501531040) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 30107837760 (.node 29900911040 (.node 29863959840 (.node 29839773600 (.leaf 29797447680) .empty) (.leaf 29869076160)) (.node 30081971920 (.leaf 30063496320) (.leaf 30088438380))) (.node 30437627220 (.node 30263032800 (.leaf 30214023840) (.leaf 30418227840)) (.node 30462569280 (.leaf 30457026600) (.leaf 30573422880))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 23 4 10501531040) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 30994666560 (.node 30838167360 (.node 30806215440 (.leaf 30728617920) (.leaf 30832081280)) (.node 30961410480 (.leaf 30845014200) (.leaf 30982573440))) (.node 31194203040 (.node 31094434800 (.leaf 31039008000) (.leaf 31169698560)) (.node 31401129760 (.leaf 31337460000) (.leaf 31405832640))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 23 4 10501531040) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 30625154560 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 23 4 10501531040) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 29719850160 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 23 4 10501531040) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 31925836800 (.node 31702114080 (.node 31582190640 (.node 31572490950 (.leaf 31426995600) .empty) (.leaf 31659788160)) (.node 31731416640 (.leaf 31726300320) (.leaf 31763251520))) (.node 32125373280 (.node 31944312400 (.leaf 31931379480) (.leaf 31950778860)) (.node 32280568320 (.leaf 32241769560) (.leaf 32299967700))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 23 4 10501531040) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 32707354680 (.node 32519329920 (.node 32435763360 (.leaf 32324909760) (.leaf 32487495040)) (.node 32668555920 (.leaf 32590958400) (.leaf 32700507840))) (.node 32901348480 (.node 32844913920 (.leaf 32823750960) (.leaf 32857007040)) (.node 33032039040 (.leaf 32956775280) (.leaf 33056543520))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 23 4 10501531040) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 32319367080 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 23 4 10501531040) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 33564454560 (.node 33405732360 (.node 33268173120 (.node 33263470240 (.leaf 33199800480) .empty) (.leaf 33289336080)) (.node 33444531120 (.leaf 33434831430) (.leaf 33522128640))) (.node 33793719960 (.node 33625592000 (.leaf 33593757120) (.leaf 33788177280)) (.node 33813119340 (.leaf 33806652880) (.leaf 33832518720))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 23 4 10501531040) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 34530896400 (.node 34187250240 (.node 34162308180 (.leaf 34142908800) (.leaf 34181707560)) (.node 34381670400 (.leaf 34349835520) (.leaf 34453298880))) (.node 34686091440 (.node 34562848320 (.leaf 34540596090) (.leaf 34569695160)) (.node 34819115760 (.leaf 34707254400) (.leaf 34918884000))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 23 4 10501531040) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 33987713760 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 23 4 10501531040) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 33156311760 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 23 4 10501531040) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 31413301920 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 23 4 10501531040) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 27857509680 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 23 4 10501531040) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 21184122960 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 23 4 10501531040) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (23 * maximumGapScale : ℕ) 21
      (4 * (maximumGapScale / 10) : ℕ) 31944312400 =
      [0, 103463360, 2871108240, 5949143200, 6104338240, 7371764400, 11872420560, 12777724960, 15778162400, 16321345040, 17821563760, 17950892960, 18002624640, 20666806160, 20666806160, 31168337200, 33522128640, 39471271840, 42523440960, 44515110640, 52016204240] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 23 4 31944312400 = 10501531040 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 23 4 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 23 4 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 23 4 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 23 4 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 23 4 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 23 4 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 23 4 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 23 4 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 23 4 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 23 4 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 23 4 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 23 4 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 23 4 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 23 4 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 23 4 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 23 4 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 23 4 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 23 4 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 23 4 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 23 4 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 23 4 20 phases = true := by
  decide +kernel

theorem exactSample_23_4 :
    ramseyMaxGap ((23 : ℕ) : ℝ) 21 (((4 : ℕ) : ℝ)/10) =
      ((10501531040 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 23 4 (by decide) 10501531040 31944312400 phases ?_ phasesBound witnessGap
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
