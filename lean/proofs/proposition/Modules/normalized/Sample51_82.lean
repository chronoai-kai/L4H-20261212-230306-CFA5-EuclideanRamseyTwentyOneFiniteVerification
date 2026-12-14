import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 1086365280 (.node 698377680 (.node 84651840 (.leaf 0) (.leaf 465585120)) (.node 931170240 (.leaf 775975200) (.leaf 966984480))) (.node 1862340480 (.node 1280359080 (.leaf 1163962800) (.leaf 1396755360)) (.node 1928852640 (.leaf 1920538620) (.leaf 1995364800))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 51 82 27003936960) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 2677114440 (.node 2483120640 (.node 2172730560 (.leaf 2061876960) (.leaf 2327925600)) (.node 2614439520 (.leaf 2560718160) (.leaf 2666532960))) (.node 3470725440 (.node 2997204210 (.leaf 2793510720) (.leaf 3259095840)) (.node 3879876000 (.leaf 3724680960) (.leaf 3957473520))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 51 82 27003936960) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 2036934900 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 51 82 27003936960) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 4655851200 (.node 4123753920 (.node 4073869800 (.leaf 4057241760) (.leaf 4090497840)) (.node 4261894560 (.leaf 4190266080) (.leaf 4274917920))) (.node 5157250560 (.node 5079110400 (.leaf 4888643760) (.leaf 5150535390)) (.node 5292967680 (.leaf 5276631360) (.leaf 5470625160))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 51 82 27003936960) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 6119118720 (.node 5975009040 (.node 5883302880 (.leaf 5819814000) (.leaf 5909349600)) (.node 6052606560 (.leaf 5979093120) (.leaf 6110804700))) (.node 6518191680 (.node 6227200980 (.leaf 6185630880) (.leaf 6252143040)) (.node 6804705600 (.leaf 6673386720) .empty)))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 51 82 27003936960) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 5587021440 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 51 82 27003936960) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 4023985680 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 51 82 27003936960) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 8264135880 (.node 7556804640 (.node 7371764400 (.leaf 6983776800) (.leaf 7449361920)) (.node 7914947040 (.leaf 7660991520) (.leaf 8070142080))) (.node 8380532160 (.node 8314020000 (.leaf 8280763920) (.leaf 8347276080)) (.node 8465184000 (.leaf 8452160640) (.leaf 8768519760))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 51 82 27003936960) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 10010080080 (.node 9340801470 (.node 9269376480 (.leaf 9078909840) (.leaf 9311702400)) (.node 9660891240 (.leaf 9466897440) (.leaf 9777287520))) (.node 10417467060 (.node 10099615680 (.leaf 10073568960) (.leaf 10375896960)) (.node 10508921280 (.leaf 10442409120) (.leaf 10533863340))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 51 82 27003936960) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 8846117280 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 51 82 27003936960) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 11747070720 (.node 11174042880 (.node 10877761440 (.leaf 10863652800) (.leaf 10941250320)) (.node 11541610080 (.leaf 11494132650) (.leaf 11639628000))) (.node 12454401960 (.node 12227735520 (.leaf 12105213120) (.leaf 12260408160)) (.node 12537542160 (.leaf 12504286080) (.leaf 12570798240))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 51 82 27003936960) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 13657163520 (.node 13394525760 (.node 12881188320 (.leaf 12687194520) (.leaf 13036383360)) (.node 13501968480 (.leaf 13459642560) (.leaf 13647463830))) (.node 14277943680 (.node 14200346160 (.leaf 13967553600) (.leaf 14263835040)) (.node 14433138720 (.leaf 14289881760) .empty)))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 51 82 27003936960) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 12604054320 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 51 82 27003936960) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 10708457760 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 51 82 27003936960) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 6867380520 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 51 82 27003936960) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 15053918880 (.node 14724129420 (.node 14632675200 (.leaf 14607733140) (.leaf 14699187360)) (.node 14898723840 (.leaf 14765699520) (.leaf 15041980800))) (.node 15674699040 (.node 15131516400 (.leaf 15068027520) (.leaf 15364308960)) (.node 15872220000 (.leaf 15829894080) (.leaf 15937336800))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 51 82 27003936960) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 17071454400 (.node 16761064320 (.node 16676412480 (.leaf 16295479200) (.leaf 16689435840)) (.node 16827576480 (.leaf 16794320400) (.leaf 16877460600))) (.node 17790252480 (.node 17584791840 (.leaf 17226649440) (.leaf 17692234560)) (.node 18157819680 (.leaf 17837729910) (.leaf 18274215960))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 51 82 27003936960) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 15946290360 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 51 82 27003936960) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 19022477760 (.node 18822941280 (.node 18476377920 (.leaf 18468209760) (.leaf 18623404800)) (.node 18914395500 (.leaf 18889453440) (.leaf 18955965600))) (.node 19321782480 (.node 19232246880 (.leaf 19166587440) (.leaf 19258293600)) (.node 19670971320 (.leaf 19554575040) (.leaf 19864965120))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 51 82 27003936960) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 20951330400 (.node 20485745280 (.node 20062486080 (.leaf 20020160160) (.leaf 20252952720)) (.node 20866678560 (.leaf 20563342800) (.leaf 20879701920))) (.node 21067726680 (.node 21017842560 (.leaf 20984586480) (.leaf 21051098640)) (.node 21184122960 (.leaf 21084354720) .empty)))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 51 82 27003936960) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 19991061090 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 51 82 27003936960) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 18454101120 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 51 82 27003936960) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 22658475840 (.node 21960098160 (.node 21670871040 (.leaf 21416915520) (.leaf 21882500640)) (.node 22464482040 (.leaf 22348085760) (.leaf 22527156960))) (.node 23146231680 (.node 23079719520 (.leaf 22813670880) (.leaf 23104661580)) (.node 23221057860 (.leaf 23212743840) (.leaf 23279256000))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 51 82 27003936960) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 24181327170 (.node 23977633680 (.node 23744841120 (.leaf 23512048560) (.leaf 23861237400)) (.node 24055231200 (.leaf 24038894880) (.leaf 24174612000))) (.node 24725020320 (.node 24443218800 (.leaf 24252752160) (.leaf 24676011360)) (.node 25069968000 (.leaf 25056944640) (.leaf 25141596480))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 51 82 27003936960) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 23422512960 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 51 82 27003936960) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 25822067040 (.node 25374389040 (.node 25274620800 (.leaf 25257992760) (.leaf 25307876880)) (.node 25607181600 (.leaf 25451986560) (.leaf 25762376640))) (.node 26538351840 (.node 26072766720 (.leaf 25861137120) (.leaf 26334658350)) (.node 26665329600 (.leaf 26654748120) (.leaf 26717423040))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 51 82 27003936960) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 27469522080 (.node 27294927660 (.node 27003936960 (.leaf 26848741920) (.leaf 27159132000)) (.node 27403009920 (.leaf 27336497760) (.leaf 27411323940))) (.node 28167899760 (.node 27935107200 (.leaf 27818710920) (.leaf 28051503480)) (.node 28364878080 (.leaf 28245497280) .empty)))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 51 82 27003936960) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 26771144400 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 51 82 27003936960) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 25241364720 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 51 82 27003936960) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 21261720480 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 51 82 27003936960) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 14566163040 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 51 82 27003936960) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 29464886880 (.node 28866277440 (.node 28555887360 (.leaf 28487989530) (.leaf 28633484880)) (.node 29331862560 (.leaf 29247210720) (.leaf 29448258840))) (.node 30012333120 (.node 29531399040 (.leaf 29498142960) (.leaf 29564655120)) (.node 30263032800 (.leaf 30051403200) (.leaf 30287537280))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 51 82 27003936960) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 31659788160 (.node 31194203040 (.node 30961410480 (.leaf 30855595680) (.leaf 30973662720)) (.node 31593276000 (.leaf 31526763840) (.leaf 31601590020))) (.node 32358165840 (.node 31726300320 (.leaf 31717986300) (.leaf 32125373280)) (.node 32555144160 (.leaf 32463980640) (.leaf 32590958400))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 51 82 27003936960) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 30728617920 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 51 82 27003936960) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 67642866720 (.node 33638524920 (.node 33056543520 (.leaf 32823750960) (.leaf 33307243200)) (.node 33754921200 (.leaf 33721665120) (.leaf 67626238680))) (.node 67779391680 (.node 67709378880 (.leaf 67676122800) (.leaf 67742634960)) (.node 67975427520 (.leaf 67820232480) (.leaf 68130622560))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 51 82 27003936960) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 69085668960 (.node 68702904270 (.node 68441012640 (.leaf 68229383040) (.leaf 68465517120)) (.node 69022994040 (.leaf 68906597760) (.leaf 69033575520))) (.node 69771255840 (.node 69372182880 (.leaf 69139390320) (.leaf 69704743680)) (.node 69837768000 (.leaf 69779569860) .empty)))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 51 82 27003936960) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 68190312960 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 51 82 27003936960) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 32678255610 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 51 82 27003936960) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 71001730800 (.node 70641960480 (.node 70303353120 (.leaf 69904280160) (.leaf 70536145680)) (.node 70768938240 (.leaf 70733124000) (.leaf 70856235450))) (.node 71866388880 (.node 71485223040 (.leaf 71234523360) (.leaf 71816504760)) (.node 71932901040 (.leaf 71899644960) (.leaf 71966157120))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 51 82 27003936960) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 73562448960 (.node 73009566630 (.node 72419649120 (.leaf 72380579040) (.leaf 72631278720)) (.node 73223841600 (.leaf 73096863840) (.leaf 73329656400))) (.node 74086232220 (.node 73969835940 (.leaf 73961521920) (.leaf 74028034080)) (.node 74493619200 (.leaf 74094546240) (.leaf 74714159520))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 51 82 27003936960) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 72049297320 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 51 82 27003936960) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 76156423200 (.node 75424789440 (.node 74959204320 (.leaf 74832226560) (.leaf 75308393160)) (.node 75675489120 (.leaf 75636419040) (.leaf 76123167120))) (.node 77054337360 (.node 76239563400 (.leaf 76189679280) (.leaf 76821544800)) (.node 77287129920 (.leaf 77199832710) (.leaf 77322944160))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 51 82 27003936960) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 78683885280 (.node 78276498300 (.node 77752715040 (.leaf 77636318760) (.leaf 78218300160)) (.node 78351324480 (.leaf 78284812320) (.leaf 78528690240))) (.node 79022492640 (.node 78916677840 (.leaf 78839080320) (.leaf 78970399200)) (.node 79149470400 (.leaf 79033074120) .empty)))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 51 82 27003936960) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 77519922480 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 51 82 27003936960) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 74726411760 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 51 82 27003936960) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 69895966140 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 51 82 27003936960) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 80313433200 (.node 79925445600 (.node 79826685120 (.leaf 79615055520) (.leaf 79865755200)) (.node 80235835680 (.leaf 80080640640) (.leaf 80276676480))) (.node 80429829480 (.node 80379945360 (.leaf 80346689280) (.leaf 80413201440)) (.node 80546225760 (.leaf 80446457520) (.leaf 80617854240))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 51 82 27003936960) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 81710188560 (.node 81322200960 (.node 81011810880 (.leaf 80962801920) (.leaf 81244603440)) (.node 81513210240 (.leaf 81435070080) (.leaf 81632591040))) (.node 82408566240 (.node 81942981120 (.leaf 81826584840) (.leaf 82175773680)) (.node 82475078400 (.leaf 82466764380) (.leaf 82541590560))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 51 82 27003936960) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 80630877600 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 51 82 27003936960) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 83339736480 (.node 83106943920 (.node 82874151360 (.leaf 82608102720) (.leaf 83029346400)) (.node 83212758720 (.leaf 83160665280) (.leaf 83223340200))) (.node 84270906720 (.node 83805321600 (.leaf 83543429970) (.leaf 84016951200)) (.node 84503699280 (.leaf 84426101760) (.leaf 84603467520))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 51 82 27003936960) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 85434869520 (.node 84808120320 (.node 84669979680 (.leaf 84636723600) (.leaf 84736491840)) (.node 85124479440 (.leaf 84821143680) (.leaf 85202076960))) (.node 85822857120 (.node 85667662080 (.leaf 85625336160) (.leaf 85696761150)) (.node 86133247200 (.leaf 86016850920) .empty)))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 51 82 27003936960) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 84620095560 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 51 82 27003936960) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 82583160660 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 51 82 27003936960) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 86731856640 (.node 86525318880 (.node 86455575360 (.leaf 86429528640) (.leaf 86521234800)) (.node 86657030460 (.leaf 86598832320) (.leaf 86665344480))) (.node 87064417440 (.node 86798368800 (.leaf 86773426740) (.leaf 86864880960)) (.node 87211444320 (.leaf 87180813720) (.leaf 87219612480))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 51 82 27003936960) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 88616367840 (.node 87917990160 (.node 87530002560 (.leaf 87413606280) (.leaf 87850092330)) (.node 88103030400 (.leaf 87995587680) (.leaf 88461172800))) (.node 88893501840 (.node 88826989680 (.leaf 88810361640) (.leaf 88860245760)) (.node 88998386400 (.leaf 88926757920) .empty)))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 51 82 27003936960) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 87350931360 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 51 82 27003936960) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 90619794720 (.node 89857928160 (.node 89750485440 (.leaf 89392343040) (.leaf 89815602240)) (.node 90323513280 (.leaf 90013123200) (.leaf 90556305840))) (.node 90988634880 (.node 90922122720 (.leaf 90645841440) (.leaf 90963692820)) (.node 91080089100 (.leaf 91055147040) (.leaf 91254683520))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 51 82 27003936960) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 92293296480 (.node 92030658720 (.node 91487476080 (.leaf 91423987200) (.leaf 91720268640)) (.node 92185853760 (.leaf 92040358410) (.leaf 92228179680))) (.node 93000627720 (.node 92773961280 (.leaf 92651438880) (.leaf 92806633920)) (.node 93117024000 (.leaf 93083767920) .empty)))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 51 82 27003936960) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 91409878560 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 51 82 27003936960) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 89011409760 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 51 82 27003936960) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 86366039760 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 51 82 27003936960) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 79353163890 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 51 82 27003936960) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 28400692320 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 51 82 27003936960) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (51 * maximumGapScale : ℕ) 21
      (82 * (maximumGapScale / 10) : ℕ) 71001730800 =
      [0, 4190266080, 6285399120, 13501968480, 16761064320, 19088989920, 28633484880, 32125373280, 43532208720, 70536145680, 70536145680, 74028034080, 79615055520, 86133247200, 90090720720, 101264763600, 109878088320, 111042051120, 111740428800, 114766732080, 117560242800] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 51 82 71001730800 = 27003936960 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 51 82 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 51 82 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 51 82 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 51 82 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 51 82 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 51 82 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 51 82 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 51 82 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 51 82 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 51 82 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 51 82 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 51 82 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 51 82 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 51 82 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 51 82 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 51 82 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 51 82 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 51 82 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 51 82 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 51 82 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 51 82 20 phases = true := by
  decide +kernel

theorem exactSample_51_82 :
    ramseyMaxGap ((51 : ℕ) : ℝ) 21 (((82 : ℕ) : ℝ)/10) =
      ((27003936960 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 51 82 (by decide) 27003936960 71001730800 phases ?_ phasesBound witnessGap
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
