import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 123243120 (.node 51731680 (.node 12252240 (.leaf 0) (.leaf 21162960)) (.node 99768240 (.leaf 77597520) .empty)) (.node 190466640 (.node 181060880 (.leaf 155195040) .empty) (.node 232792560 (.leaf 199536480) .empty)))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 8 1 3990729600) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 424504080 (.node 359770320 (.node 310390080 (.leaf 299304720) (.leaf 340235280)) (.node 387987600 (.leaf 376049520) .empty)) (.node 477837360 (.node 465585120 (.leaf 432329040) .empty) (.node 517316800 (.leaf 486748080) .empty)))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 8 1 3990729600) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 266048640 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 8 1 3990729600) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 665121600 (.node 620780160 (.node 588828240 (.leaf 565353360) (.leaf 598609440)) (.node 656051760 (.leaf 646646000) .empty)) (.node 764889840 (.node 731633760 (.leaf 698377680) .empty) (.node 805820400 (.leaf 775975200) .empty)))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 8 1 3990729600) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 952333200 (.node 877448880 (.node 853572720 (.leaf 841634640) .empty) (.node 931170240 (.leaf 897914160) .empty)) (.node 1008767760 (.node 992431440 (.leaf 982901920) .empty) (.node 1054413360 (.leaf 1030938480) .empty)))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 8 1 3990729600) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 825355440 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 8 1 3990729600) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 543182640 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 8 1 3990729600) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 1218737520 (.node 1121636880 (.node 1086365280 (.leaf 1064194560) (.leaf 1112231120)) (.node 1163962800 (.leaf 1130706720) .empty)) (.node 1271405520 (.node 1241560320 (.leaf 1230474960) .empty) (.node 1319157840 (.leaf 1307219760) .empty)))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 8 1 3990729600) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 1519998480 (.node 1417918320 (.node 1396755360 (.leaf 1363499280) .empty) (.node 1474352880 (.leaf 1458016560) .empty)) (.node 1551950400 (.node 1529779680 (.leaf 1526084560) .empty) (.node 1587222000 (.leaf 1577816240) .empty)))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 8 1 3990729600) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 1343034000 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 8 1 3990729600) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 1784742960 (.node 1707145440 (.node 1684322640 (.leaf 1629547920) (.leaf 1696060080)) (.node 1772804880 (.leaf 1714199760) .empty)) (.node 1862340480 (.node 1829084400 (.leaf 1808619120) .empty) (.node 1928852640 (.leaf 1883503440) .empty)))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 8 1 3990729600) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 2061876960 (.node 2017535520 (.node 1995364800 (.leaf 1991669680) .empty) (.node 2052807120 (.leaf 2043401360) .empty)) (.node 2149907760 (.node 2120998880 (.leaf 2095133040) .empty) (.node 2172730560 (.leaf 2161645200) .empty)))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 8 1 3990729600) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 1972610640 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 8 1 3990729600) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 1596291840 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 8 1 3990729600) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 1060499440 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 8 1 3990729600) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 2327925600 (.node 2294669520 (.node 2250328080 (.leaf 2238390000) (.leaf 2274204240)) (.node 2314231920 (.leaf 2310018480) .empty)) (.node 2438195760 (.node 2394437760 (.leaf 2349088560) .empty) (.node 2460949920 (.leaf 2457254800) .empty)))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 8 1 3990729600) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 2638315680 (.node 2586584000 (.node 2560718160 (.leaf 2518392240) .empty) (.node 2627230320 (.leaf 2615492880) .empty)) (.node 2715913200 (.node 2703975120 (.leaf 2645370000) .empty) (.node 2760254640 (.leaf 2739789360) .empty)))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 8 1 3990729600) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 2483120640 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 8 1 3990729600) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 2926535040 (.node 2860022880 (.node 2793510720 (.leaf 2779817040) (.leaf 2814673680)) (.node 2922839920 (.leaf 2871108240) .empty)) (.node 2959791120 (.node 2952789840 (.leaf 2948705760) .empty) (.node 3052169120 (.leaf 3026303280) .empty)))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 8 1 3990729600) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 3205374480 (.node 3129766640 (.node 3110955120 (.leaf 3103900800) .empty) (.node 3181498320 (.leaf 3155632480) .empty)) (.node 3245402160 (.node 3241188720 (.leaf 3225839760) .empty) (.node 3280258800 (.leaf 3259095840) .empty)))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 8 1 3990729600) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 3092815440 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 8 1 3990729600) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 2775603600 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 8 1 3990729600) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 3418374960 (.node 3407236560 (.node 3388425040 (.leaf 3336693360) (.leaf 3392120160)) (.node 3414290880 (.leaf 3409726320) .empty)) (.node 3558400560 (.node 3491888400 (.leaf 3425376240) .empty) (.node 3576540240 (.leaf 3569485920) .empty)))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 8 1 3990729600) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 3710987280 (.node 3670959600 (.node 3647083440 (.leaf 3621217600) .empty) (.node 3706773840 (.leaf 3691424880) .empty)) (.node 3745843920 (.node 3742588080 (.leaf 3724680960) .empty) (.node 3802278480 (.leaf 3791193120) .empty)))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 8 1 3990729600) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 3595351760 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 8 1 3990729600) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 4023985680 (.node 3890961360 (.node 3875311440 (.leaf 3872821680) (.leaf 3879876000)) (.node 3957473520 (.leaf 3932969040) .empty)) (.node 4060936880 (.node 4042125360 (.leaf 4035071040) .empty) (.node 4112668560 (.leaf 4086802720) .empty)))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 8 1 3990729600) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 4267863600 (.node 4208173200 (.node 4190266080 (.leaf 4172358960) .empty) (.node 4256778240 (.leaf 4211429040) .empty)) (.node 4340896560 (.node 4338406800 (.leaf 4319595280) .empty) (.node 4356546480 (.leaf 4345461120) .empty)))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 8 1 3990729600) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 4136544720 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 8 1 3990729600) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 3854010160 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 8 1 3990729600) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 3325608000 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 8 1 3990729600) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 2179784880 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 8 1 3990729600) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 4578253680 (.node 4505220720 (.node 4489570800 (.leaf 4423058640) (.leaf 4500656160)) (.node 4526522000 (.leaf 4507710480) .empty)) (.node 4655851200 (.node 4637944080 (.leaf 4589339040) .empty) (.node 9344958480 (.leaf 9337568240) .empty)))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 8 1 3990729600) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 9472866480 (.node 9417517200 (.node 9389299920 (.leaf 9363434080) (.leaf 9401238000)) (.node 9466897440 (.leaf 9437052240) .empty)) (.node 9577751040 (.node 9544494960 (.leaf 9511238880) .empty) (.node 9596226640 (.leaf 9586820880) .empty)))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 8 1 3990729600) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 9352783440 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 8 1 3990729600) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 9818368560 (.node 9803153360 (.node 9699690000 (.leaf 9677519280) (.leaf 9777287520)) (.node 9814044240 (.leaf 9810543600) .empty)) (.node 9866823120 (.node 9854885040 (.leaf 9829019200) .empty) (.node 9902637360 (.leaf 9883102320) .empty)))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 8 1 3990729600) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 10043336160 (.node 9976824000 (.node 9938451600 (.leaf 9932482560) .empty) (.node 10010080080 (.leaf 9982692720) .empty)) (.node 10087677600 (.node 10061811760 (.leaf 10052406000) .empty) (.node 10165275120 (.leaf 10143104400) .empty)))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 8 1 3990729600) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 9910311840 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 8 1 3990729600) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 9622092480 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 8 1 3990729600) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 10320470160 (.node 10279629360 (.node 10268738480 (.leaf 10242872640) (.leaf 10276128720)) (.node 10294604320 (.leaf 10283953680) .empty)) (.node 10375896960 (.node 10368222480 (.leaf 10348687440) .empty) (.node 10404036720 (.leaf 10398067680) .empty)))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 8 1 3990729600) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 10608689520 (.node 10517991120 (.node 10475665200 (.leaf 10448277840) .empty) (.node 10553262720 (.leaf 10527396880) .empty)) (.node 10734323600 (.node 10708457760 (.leaf 10644968880) .empty) (.node 10786055280 (.leaf 10741713840) .empty)))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 8 1 3990729600) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 10442409120 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 8 1 3990729600) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 10907994240 (.node 10863652800 (.node 10833807600 (.leaf 10814272560) (.leaf 10841482080)) (.node 10905436080 (.leaf 10869621840) .empty)) (.node 10983576240 (.node 10941250320 (.leaf 10913862960) .empty) (.node 11018847840 (.leaf 10992982000) .empty)))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 8 1 3990729600) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 11240555040 (.node 11174042880 (.node 11110554000 (.leaf 11078187120) .empty) (.node 11207298960 (.leaf 11199908720) .empty)) (.node 11279857680 (.node 11259808560 (.leaf 11251640400) .empty) (.node 11307067200 (.leaf 11299392720) .empty)))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 8 1 3990729600) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 11074274640 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 8 1 3990729600) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 10794223440 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 8 1 3990729600) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 10179383760 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 8 1 3990729600) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 11458567120 (.node 11379448080 (.node 11371021200 (.leaf 11335206960) (.leaf 11373579360)) (.node 11432701280 (.leaf 11406835440) .empty)) (.node 11543772240 (.node 11539859760 (.leaf 11484432960) .empty) (.node 11576139120 (.leaf 11562030480) .empty)))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 8 1 3990729600) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 11772652320 (.node 11706140160 (.node 11672884080 (.leaf 11665493840) .empty) (.node 11745442800 (.leaf 11717225520) .empty)) (.node 11800792080 (.node 11794823040 (.leaf 11774402640) .empty) (.node 11872420560 (.leaf 11836606320) .empty)))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 8 1 3990729600) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 11639628000 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 8 1 3990729600) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 12105213120 (.node 12009357360 (.node 11950018080 (.leaf 11924152240) (.leaf 12005444880)) (.node 12041724240 (.leaf 12027615600) .empty)) (.node 12173681520 (.node 12171725280 (.leaf 12131078960) .empty) (.node 12211027920 (.leaf 12182810640) .empty)))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 8 1 3990729600) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 12363871520 (.node 12266377200 (.node 12260408160 (.leaf 12239987760) .empty) (.node 12338005680 (.leaf 12302191440) .empty)) (.node 12467334880 (.node 12415603200 (.leaf 12389737360) .empty) (.node 12474942480 (.leaf 12471030000) .empty)))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 8 1 3990729600) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 12238237440 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 8 1 3990729600) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 11898286400 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 8 1 3990729600) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 12676613040 (.node 12637310400 (.node 12570798240 (.leaf 12507309360) (.leaf 12596664080)) (.node 12648395760 (.leaf 12639266640) .empty)) (.node 12731962320 (.node 12725993280 (.leaf 12703822560) .empty) (.node 12767776560 (.leaf 12754581840) .empty)))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 8 1 3990729600) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 13036383360 (.node 12936615120 (.node 12932920000 (.leaf 12881188320) .empty) (.node 12972894480 (.leaf 12958785840) .empty)) (.node 13104851760 (.node 13102895520 (.leaf 13062249200) .empty) (.node 13220166960 (.leaf 13191578400) .empty)))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 8 1 3990729600) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 12803590800 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 8 1 3990729600) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 13476102640 (.node 13402200240 (.node 13346773440 (.leaf 13269175920) (.leaf 13398505120)) (.node 13438479600 (.leaf 13424370960) .empty)) (.node 13565457360 (.node 13527834320 (.leaf 13501968480) .empty) (.node 13570436880 (.leaf 13568480640) .empty)))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 8 1 3990729600) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 13867785360 (.node 13734761040 (.node 13698946800 (.leaf 13657163520) .empty) (.node 13812358560 (.leaf 13770575280) .empty)) (.node 13904064720 (.node 13901041440 (.leaf 13889956080) .empty) (.node 13967553600 (.leaf 13941687760) .empty)))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 8 1 3990729600) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 13601736720 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 8 1 3990729600) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 13233361680 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 8 1 3990729600) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 12493200720 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 8 1 3990729600) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 11329237920 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 8 1 3990729600) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 4398554160 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 8 1 3990729600) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (8 * maximumGapScale : ℕ) 21
      (1 * (maximumGapScale / 10) : ℕ) 3325608000 =
      [0, 931170240, 1064194560, 1596291840, 1762572240, 2560718160, 6551447760, 6551447760, 7083545040, 7981459200, 8912629440, 9477982800, 9744031440, 10542177360, 11041018560, 13701504960, 14366626560, 14798955600, 15065004240, 17559210240, 17958283200] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 8 1 3325608000 = 3990729600 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 8 1 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 8 1 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 8 1 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 8 1 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 8 1 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 8 1 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 8 1 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 8 1 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 8 1 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 8 1 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 8 1 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 8 1 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 8 1 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 8 1 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 8 1 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 8 1 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 8 1 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 8 1 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 8 1 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 8 1 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 8 1 20 phases = true := by
  decide +kernel

theorem exactSample_8_1 :
    ramseyMaxGap ((8 : ℕ) : ℝ) 21 (((1 : ℕ) : ℝ)/10) =
      ((3990729600 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 8 1 (by decide) 3990729600 3325608000 phases ?_ phasesBound witnessGap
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
