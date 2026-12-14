import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 590934960 (.node 365816880 (.node 310390080 (.node 232792560 (.leaf 99768240) .empty) (.leaf 336255920)) (.node 526846320 (.leaf 465585120) (.leaf 532097280))) (.node 825355440 (.node 672511840 (.node 640179540 (.leaf 626749200) .empty) (.leaf 698377680)) (.node 862701840 (.leaf 853572720) (.leaf 917476560))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 31 3 16432416000) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 1733011280 (.node 1280359080 (.node 1230474960 (.node 1163962800 (.leaf 1008767760) .empty) (.leaf 1248614640)) (.node 1496523600 (.leaf 1370889520) (.leaf 1707145440))) (.node 1923601680 (.node 1784742960 (.leaf 1762572240) (.leaf 1862340480)) (.node 2023504560 (.leaf 1987690320) (.leaf 2036934900))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 31 3 16432416000) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 960269310 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 31 3 16432416000) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 2627230320 (.node 2357024670 (.node 2250328080 (.node 2222110800 (.leaf 2095133040) .empty) (.leaf 2314231920)) (.node 2460949920 (.leaf 2405523120) (.leaf 2560718160))) (.node 2893278960 (.node 2677114440 (.leaf 2645370000) (.leaf 2767644880)) (.node 3159327600 (.leaf 3103900800) (.leaf 3181498320))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 31 3 16432416000) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 3802278480 (.node 3491888400 (.node 3433690260 (.node 3384445680 (.leaf 3348631440) .empty) (.leaf 3466022560)) (.node 3647083440 (.leaf 3618866160) (.leaf 3710987280))) (.node 4042125360 (.node 3957473520 (.leaf 3857705280) (.leaf 4023985680)) (.node 4164400240 (.leaf 4073869800) (.leaf 4290034320))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 31 3 16432416000) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 3259095840 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 31 3 16432416000) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 2069267200 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 31 3 16432416000) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 4781201040 (.node 4655851200 (.node 4556082960 (.node 4500656160 (.leaf 4423058640) .empty) (.leaf 4578253680)) (.node 4714049340 (.leaf 4681717040) (.leaf 4745386800))) (.node 5107742640 (.node 5015621520 (.leaf 4888643760) (.leaf 5043838800)) (.node 5199033840 (.leaf 5162517360) (.leaf 5254460640))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 31 3 16432416000) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 5897411520 (.node 5686789680 (.node 5470625160 (.node 5438880720 (.leaf 5420741040) .empty) (.leaf 5561155600)) (.node 5790714930 (.leaf 5721796080) (.leaf 5819814000))) (.node 6052606560 (.node 5975009040 (.leaf 5952838320) (.leaf 5989117680)) (.node 6110804700 (.leaf 6078472400) (.leaf 6142142160))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 31 3 16432416000) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 5354228880 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 31 3 16432416000) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 6957910960 (.node 6595789200 (.node 6440594160 (.node 6412376880 (.leaf 6285399120) .empty) (.leaf 6559272720)) (.node 6750984240 (.leaf 6651216000) (.leaf 6867380520))) (.node 7349593680 (.node 7216569360 (.leaf 7187470290) (.leaf 7294166880)) (.node 7385873040 (.leaf 7371764400) (.leaf 7449361920))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 31 3 16432416000) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 7914947040 (.node 7682154480 (.node 7574711760 (.node 7538897520 (.leaf 7507560060) .empty) (.leaf 7615642320)) (.node 7837349520 (.leaf 7809132240) (.leaf 7881690960))) (.node 8123235120 (.node 7992544560 (.leaf 7956028080) (.leaf 8047971360)) (.node 8264135880 (.leaf 8147739600) (.leaf 8354666320))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 31 3 16432416000) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 7475227760 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 31 3 16432416000) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 6177956400 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 31 3 16432416000) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 4325040720 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 31 3 16432416000) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 9012397680 (.node 8782628400 (.node 8746349040 (.node 8690922240 (.leaf 8613324720) .empty) (.leaf 8768519760)) (.node 8904315420 (.leaf 8899838640) (.leaf 8935652880))) (.node 9352783440 (.node 9278446320 (.node 9205887600 (.leaf 9078909840) .empty) (.leaf 9311702400)) (.node 9407558160 (.leaf 9389299920) (.leaf 9444726720))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 31 3 16432416000) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 10296594000 (.node 10010080080 (.node 9751421680 (.node 9660891240 (.leaf 9544494960) .empty) (.leaf 9980981010)) (.node 10143104400 (.leaf 10087677600) (.leaf 10179383760))) (.node 10423933520 (.node 10332408240 (.leaf 10301070780) (.leaf 10409153040)) (.node 10514463960 (.leaf 10475665200) (.leaf 10602642960))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 31 3 16432416000) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 9519990480 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 31 3 16432416000) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 11406835440 (.node 10941250320 (.node 10804313520 (.node 10786055280 (.leaf 10708457760) .empty) (.leaf 10841482080)) (.node 11290439160 (.leaf 11057646600) (.leaf 11377736370))) (.node 11693349360 (.node 11539859760 (.leaf 11484432960) (.leaf 11576139120)) (.node 11729163600 (.leaf 11697826140) (.leaf 11805908400))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 31 3 16432416000) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 12338005680 (.node 12071957040 (.node 11921429520 (.node 11911219320 (.leaf 11872420560) .empty) (.leaf 11999398320)) (.node 12182810640 (.leaf 12105213120) (.leaf 12201068880))) (.node 12770334720 (.node 12549635280 (.leaf 12454401960) (.leaf 12700127440)) (.node 12881188320 (.leaf 12803590800) (.leaf 12936615120))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 31 3 16432416000) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 11820688880 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 31 3 16432416000) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 10675201680 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 31 3 16432416000) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 13468712400 (.node 13217444240 (.node 13125918960 (.node 13094581500 (.leaf 13090104720) .empty) (.leaf 13202663760)) (.node 13307974680 (.leaf 13269175920) (.leaf 13318184880))) (.node 13652598960 (.node 13579566000 (.leaf 13501968480) (.leaf 13597824240)) (.node 13851157320 (.leaf 13734761040) (.leaf 13946390640))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 31 3 16432416000) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 14599419120 (.node 14369649840 (.node 14277943680 (.node 14200346160 (.leaf 14167090080) .empty) (.leaf 14333370480)) (.node 14486860080 (.leaf 14451045840) (.leaf 14491336860))) (.node 14811426630 (.node 14665931280 (.leaf 14614199600) (.leaf 14704730040)) (.node 14898723840 (.leaf 14865467760) (.leaf 14976321360))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 31 3 16432416000) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 14096882800 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 31 3 16432416000) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 15730125840 (.node 15563845440 (.node 15343146000 (.node 15247912680 (.leaf 15131516400) .empty) (.leaf 15493638160)) (.node 15674699040 (.leaf 15597101520) (.leaf 15719623920))) (.node 15888092220 (.node 15847801200 (.leaf 15766405200) (.leaf 15883615440)) (.node 16010954960 (.leaf 15996174480) (.leaf 16101485400))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 31 3 16432416000) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 16960600800 (.node 16446109680 (.node 16295479200 (.node 16262223120 (.leaf 16217881680) .empty) (.leaf 16373076720)) (.node 16709332640 (.leaf 16528271760) (.leaf 16739901360))) (.node 17163160560 (.node 17071454400 (.leaf 16993856880) (.leaf 17116379280)) (.node 17280370800 (.leaf 17244556560) (.leaf 17284847580))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 31 3 16432416000) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 16208181990 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 31 3 16432416000) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 15049354320 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 31 3 16432416000) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 12972894480 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 31 3 16432416000) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 8584225650 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 31 3 16432416000) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 17925027120 (.node 17692234560 (.node 17614637040 (.node 17604937350 (.leaf 17498240760) .empty) (.leaf 17658978480)) (.node 17842865040 (.leaf 17769832080) (.leaf 17897639760))) (.node 18390612240 (.node 18191075760 (.node 18136656720 (.leaf 18106088000) .empty) (.leaf 18357356160)) (.node 18468209760 (.leaf 18442343920) (.leaf 18507008520))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 31 3 16432416000) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 19055733840 (.node 18856197360 (.node 18681602940 (.node 18677126160 (.leaf 18641311920) .empty) (.leaf 18804465680)) (.node 19001692710 (.leaf 18894996120) (.leaf 19011392400))) (.node 19294395120 (.node 19110152880 (.leaf 19088989920) (.leaf 19166587440)) (.node 19502843360 (.leaf 19321782480) (.leaf 19517818320))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 31 3 16432416000) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 18559915920 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 31 3 16432416000) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 20201221040 (.node 19864965120 (.node 19787367600 (.node 19754111520 (.leaf 19587831120) .empty) (.leaf 19839099280)) (.node 20038067280 (.leaf 20002253040) (.leaf 20078358300))) (.node 20408147760 (.node 20291751480 (.leaf 20252952720) (.leaf 20398448070)) (.node 20485745280 (.leaf 20452489200) (.leaf 20506908240))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 31 3 16432416000) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 21235854640 (.node 20984586480 (.node 20914573680 (.node 20718537840 (.leaf 20691150480) .empty) (.leaf 20930167440)) (.node 21150866880 (.leaf 21028927920) (.leaf 21184122960))) (.node 21597976400 (.node 21434822640 (.leaf 21399008400) (.leaf 21475113660)) (.node 21688506840 (.leaf 21649708080) (.leaf 21804903120))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 31 3 16432416000) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 20563342800 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 31 3 16432416000) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 19533412080 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 31 3 16432416000) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 44396866800 (.node 22115293200 (.node 21960098160 (.node 21903663600 (.leaf 21882500640) .empty) (.leaf 22087905840)) (.node 44346982680 (.leaf 44256452240) (.leaf 44378727120))) (.node 44764639920 (.node 44618574000 (.leaf 44463378960) (.leaf 44667072450)) (.node 44801986320 (.leaf 44773769040) (.leaf 44928964080))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 31 3 16432416000) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 45394549200 (.node 45161756640 (.node 45084159120 (.node 45036406800 (.leaf 45000592560) .empty) (.leaf 45095244480)) (.node 45291085840 (.leaf 45261524880) (.leaf 45352223280))) (.node 45743738040 (.node 45627341760 (.leaf 45527573520) (.leaf 45653207600)) (.node 45793622160 (.leaf 45775482480) (.leaf 45860134320))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 31 3 16432416000) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 44987162220 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 31 3 16432416000) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 46480914480 (.node 46325719440 (.node 46161395280 (.node 46105179120 (.leaf 46063827810) .empty) (.leaf 46170524400)) (.node 46397347920 (.leaf 46383917580) (.leaf 46433162160))) (.node 46658280240 (.node 46558512000 (.leaf 46491999840) (.leaf 46597310760)) (.node 46748978640 (.leaf 46687841200) (.leaf 46791304560))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 31 3 16432416000) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 47501934480 (.node 47190377520 (.node 47140493400 (.node 47049962960 (.leaf 47024097120) .empty) (.leaf 47172237840)) (.node 47373285960 (.leaf 47256889680) (.leaf 47460583170))) (.node 47722474800 (.node 47567279760 (.leaf 47558150640) (.leaf 47612925360)) (.node 47780672940 (.leaf 47758289040) (.leaf 47794103280))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 31 3 16432416000) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 46924328880 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 31 3 16432416000) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 46015329360 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 31 3 16432416000) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 21849244560 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 31 3 16432416000) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 48537248760 (.node 48145734000 (.node 47994066120 (.node 47955267360 (.leaf 47888755200) .empty) (.leaf 48084596560)) (.node 48420852480 (.leaf 48188059920) (.leaf 48446718320))) (.node 48853181520 (.node 48653645040 (.node 48587132880 (.leaf 48568993200) .empty) (.leaf 48782974240)) (.node 49009680720 (.leaf 48964035120) (.leaf 49119230160))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 31 3 16432416000) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 49584815280 (.node 49352022720 (.node 49274425200 (.node 49190858640 (.leaf 49177428300) .empty) (.leaf 49285510560)) (.node 49481351920 (.leaf 49390821480) (.leaf 49542489360))) (.node 49903373520 (.node 49843473680 (.leaf 49817607840) (.leaf 49895205360)) (.node 49965748560 (.leaf 49934004120) (.leaf 49983888240))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 31 3 16432416000) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 49155044400 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 31 3 16432416000) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 50671180560 (.node 50515985520 (.node 50360790480 (.node 50249936880 (.leaf 50179729600) .empty) (.leaf 50406436080)) (.node 50574183660 (.leaf 50551799760) (.leaf 50587614000))) (.node 50878107280 (.node 50748778080 (.leaf 50682265920) (.leaf 50787576840)) (.node 50939244720 (.leaf 50894273430) (.leaf 50981570640))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 31 3 16432416000) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 51757545840 (.node 51380643600 (.node 51330759480 (.node 51300128880 (.leaf 51291960720) .empty) (.leaf 51362503920)) (.node 51576484960 (.leaf 51447155760) (.leaf 51646692240))) (.node 51948555120 (.node 51857966160 (.leaf 51803191440) (.leaf 51912740880)) (.node 51984369360 (.leaf 51970939020) (.leaf 52067935920))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 31 3 16432416000) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 51214363200 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 31 3 16432416000) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 50050400400 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 31 3 16432416000) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 52792179440 (.node 52378326000 (.node 52291028790 (.node 52274862640 (.leaf 52184332200) .empty) (.leaf 52336000080)) (.node 52688716080 (.leaf 52611118560) (.leaf 52777398960))) (.node 53254721520 (.node 53043447600 (.leaf 52843911120) (.leaf 53154301200)) (.node 53345310480 (.leaf 53309496240) (.leaf 53367694380))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 31 3 16432416000) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 54188934800 (.node 53775081360 (.node 53701567920 (.node 53687784150 (.leaf 53671618000) .empty) (.leaf 53732755440)) (.node 54085471440 (.leaf 54007873920) (.leaf 54174154320))) (.node 54589855320 (.node 54440202960 (.leaf 54240666480) (.leaf 54551056560)) (.node 54706251600 (.leaf 54651476880) (.leaf 54742065840))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 31 3 16432416000) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 53581087560 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 31 3 16432416000) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 55570909680 (.node 55129510800 (.node 55084539510 (.node 55068373360 (.leaf 54977842920) .empty) (.leaf 55098323280)) (.node 55404629280 (.leaf 55171836720) (.leaf 55482226800))) (.node 56048232240 (.node 55836958320 (.leaf 55585690160) (.leaf 55947811920)) (.node 56138821200 (.leaf 56103006960) (.leaf 56161205100))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 31 3 16432416000) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 57499762320 (.node 56801384640 (.node 56526266160 (.node 56481294870 (.leaf 56465128720) .empty) (.leaf 56568592080)) (.node 56967665040 (.leaf 56878982160) (.leaf 57233713680))) (.node 57861884080 (.node 57557960460 (.leaf 57535576560) (.leaf 57771353640)) (.node 57965347440 (.leaf 57923021520) (.leaf 58198140000))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 31 3 16432416000) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 56374598280 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 31 3 16432416000) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 54764449740 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 31 3 16432416000) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 52079021280 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 31 3 16432416000) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 47877669840 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 31 3 16432416000) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 17407710320 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 31 3 16432416000) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (31 * maximumGapScale : ℕ) 21
      (3 * (maximumGapScale / 10) : ℕ) 17897639760 =
      [0, 7285037760, 7394587200, 10133323200, 11803952160, 12187375200, 12187375200, 28619791200, 28893664800, 33576903360, 37383746400, 39848608800, 40012932960, 45490404960, 45545179680, 53569676160, 56993096160, 57321744480, 61566785280, 71015424480, 71234523360] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 31 3 17897639760 = 16432416000 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 31 3 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 31 3 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 31 3 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 31 3 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 31 3 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 31 3 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 31 3 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 31 3 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 31 3 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 31 3 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 31 3 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 31 3 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 31 3 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 31 3 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 31 3 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 31 3 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 31 3 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 31 3 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 31 3 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 31 3 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 31 3 20 phases = true := by
  decide +kernel

theorem exactSample_31_3 :
    ramseyMaxGap ((31 : ℕ) : ℝ) 21 (((3 : ℕ) : ℝ)/10) =
      ((16432416000 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 31 3 (by decide) 16432416000 17897639760 phases ?_ phasesBound witnessGap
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
