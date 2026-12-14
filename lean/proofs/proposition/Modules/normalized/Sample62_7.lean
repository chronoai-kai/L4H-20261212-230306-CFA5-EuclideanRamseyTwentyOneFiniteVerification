import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 1020705840 (.node 853572720 (.node 498841200 (.node 411863760 (.leaf 232792560) .empty) (.leaf 698377680)) (.node 989368380 (.leaf 931170240) (.leaf 1008767760))) (.node 1596291840 (.node 1241560320 (.node 1163962800 (.leaf 1112231120) .empty) (.leaf 1370889520)) (.node 1798851600 (.leaf 1745944200) (.leaf 1883503440))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 62 7 32590958400) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 3670959600 (.node 2741779040 (.node 2483120640 (.node 2345832720 (.leaf 2128389120) .empty) (.leaf 2693742480)) (.node 2998915920 (.leaf 2793510720) (.leaf 3491888400))) (.node 4112668560 (.node 3761437680 (.leaf 3757937040) (.leaf 3957473520)) (.node 4241997760 (.leaf 4190266080) (.leaf 4267863600))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 62 7 32590958400) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1978736760 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 62 7 32590958400) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 5237832600 (.node 5005040040 (.node 4855387680 (.node 4500656160 (.leaf 4423058640) .empty) (.leaf 4970805840)) (.node 5142599280 (.leaf 5057947440) (.leaf 5227251120))) (.node 5952838320 (.node 5604928560 (.leaf 5387484960) (.leaf 5742216480)) (.node 6052606560 (.leaf 5994408420) (.leaf 6258011760))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 62 7 32590958400) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 7630422800 (.node 7371764400 (.node 7020533520 (.node 7017032880 (.leaf 6930055440) .empty) (.leaf 7216569360)) (.node 7501093600 (.leaf 7449361920) (.leaf 7526959440))) (.node 8114483520 (.node 7759752000 (.leaf 7682154480) (.leaf 8081227440)) (.node 8317043280 (.leaf 8229901680) (.leaf 8401695120))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 62 7 32590958400) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 6750984240 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 62 7 32590958400) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 4371326960 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 62 7 32590958400) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 9311702400 (.node 9001312320 (.node 8846117280 (.node 8646580800 (.leaf 8496928440) .empty) (.leaf 8864024400)) (.node 9211934160 (.leaf 9178678080) (.leaf 9253504260))) (.node 10475665200 (.node 10242872640 (.node 10189151280 (.leaf 10010080080) .empty) (.leaf 10276128720)) (.node 10708457760 (.leaf 10630860240) (.leaf 10760189440))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 62 7 32590958400) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 11745442800 (.node 11357826480 (.node 11018847840 (.node 10941250320 (.leaf 10889518640) .empty) (.leaf 11340323280)) (.node 11514278160 (.leaf 11488997520) (.leaf 11660790960))) (.node 12123120240 (.node 11905676640 (.leaf 11756024280) (.leaf 12105213120)) (.node 12437773920 (.leaf 12260408160) (.leaf 12512600100))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 62 7 32590958400) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 10786055280 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 62 7 32590958400) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 13967553600 (.node 13535224560 (.node 13460887440 (.node 13448247120 (.leaf 13269175920) .empty) (.leaf 13501968480)) (.node 13734761040 (.leaf 13631297680) (.leaf 13889956080))) (.node 14277943680 (.node 14148614480 (.leaf 14045151120) (.leaf 14200346160)) (.node 14599419120 (.leaf 14510736240) (.leaf 14616922320))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 62 7 32590958400) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 15771695940 (.node 15164772480 (.node 15004538640 (.node 14919886800 (.leaf 14773374000) .empty) (.leaf 15015120120)) (.node 15519504000 (.leaf 15364308960) (.leaf 15696869760))) (.node 16761064320 (.node 16707342960 (.leaf 16528271760) (.leaf 16719983280)) (.node 16890393520 (.leaf 16794320400) (.leaf 16993856880))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 62 7 32590958400) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 14748093360 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 62 7 32590958400) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 12570798240 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 62 7 32590958400) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 8486346960 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 62 7 32590958400) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 18263634480 (.node 17858514960 (.node 17459442000 (.node 17407710320 (.leaf 17226649440) .empty) (.leaf 17769832080)) (.node 18032469840 (.leaf 17925027120) (.leaf 18178982640))) (.node 18778599840 (.node 18423868320 (.node 18348286320 (.leaf 18274215960) .empty) (.leaf 18623404800)) (.node 18955965600 (.leaf 18954215280) (.leaf 19030791780))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 62 7 32590958400) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 20408147760 (.node 20053416240 (.node 19979079120 (.node 19966438800 (.leaf 19787367600) .empty) (.leaf 20020160160)) (.node 20252952720 (.leaf 20149489360) (.leaf 20278818560))) (.node 21117610800 (.node 20718537840 (.leaf 20485745280) (.leaf 21028927920)) (.node 21438078480 (.leaf 21291565680) (.leaf 21522730320))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 62 7 32590958400) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 19488062880 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 62 7 32590958400) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 23046463440 (.node 22213311120 (.node 21950969040 (.node 21882500640 (.leaf 21607382160) .empty) (.leaf 22037695680)) (.node 22616692560 (.leaf 22215061440) (.leaf 22747158720))) (.node 23312512080 (.node 23238174960 (.leaf 23225534640) (.leaf 23279256000)) (.node 23512048560 (.leaf 23408585200) (.leaf 23537914400))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 62 7 32590958400) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 25141596480 (.node 24550661520 (.node 24288023760 (.node 24035831820 (.leaf 23744841120) .empty) (.leaf 24376706640)) (.node 24792407640 (.leaf 24781826160) (.leaf 24866478000))) (.node 25875788400 (.node 25296791520 (.leaf 25210064880) (.leaf 25474157280)) (.node 26305559280 (.leaf 26006254560) (.leaf 26538351840))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 62 7 32590958400) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 23667243600 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 62 7 32590958400) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 21533311800 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 62 7 32590958400) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 27547119600 (.node 26797010240 (.node 26667681040 (.node 26615949360 (.leaf 26571607920) .empty) (.leaf 26771144400)) (.node 27003936960 (.leaf 26926339440) (.leaf 27294927660))) (.node 28051503480 (.node 27809757360 (.leaf 27635802480) (.leaf 28040922000)) (.node 28297228960 (.leaf 28125573840) (.leaf 28400692320))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 62 7 32590958400) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 29809699920 (.node 29265350400 (.node 28733253120 (.node 28699997040 (.leaf 28555887360) .empty) (.leaf 29134884240)) (.node 29668118480 (.leaf 29564655120) (.leaf 29797447680))) (.node 30030240240 (.node 29875045200 (.leaf 29830703760) (.leaf 29926776880)) (.node 30441050640 (.leaf 30185435280) (.leaf 30554023500))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 62 7 32590958400) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 28469160720 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 62 7 32590958400) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 31728256560 (.node 31384669680 (.node 31300017840 (.node 31068853200 (.leaf 30894898320) .empty) (.leaf 31310599320)) (.node 31556324800 (.leaf 31469321520) (.leaf 31659788160))) (.node 32393980080 (.node 31959092880 (.leaf 31814983200) (.leaf 32358165840)) (.node 32823750960 (.leaf 32524446240) (.leaf 32927214320))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 62 7 32590958400) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 34146992880 (.node 33700146480 (.node 33289336080 (.node 33185872720 (.leaf 33134141040) .empty) (.leaf 33444531120)) (.node 33813119340 (.leaf 33719106960) (.leaf 34065311280))) (.node 34569695160 (.node 34327949040 (.leaf 34153994160) (.leaf 34559113680)) (.node 34728417360 (.leaf 34643765520) (.leaf 34815420640))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 62 7 32590958400) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 33056543520 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 62 7 32590958400) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 30806215440 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 62 7 32590958400) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 26550604080 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 62 7 32590958400) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 17149051920 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 62 7 32590958400) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 36315639360 (.node 35927651760 (.node 35653075920 (.node 35218188720 (.leaf 35074079040) .empty) (.leaf 35783542080)) (.node 36186310160 (.leaf 36082846800) (.leaf 36238041840))) (.node 36959242320 (.node 36548431920 (.node 36444968560 (.leaf 36393236880) .empty) (.leaf 36703626960)) (.node 37072215180 (.leaf 36978202800) (.leaf 37324407120))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 62 7 32590958400) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 38477284560 (.node 37987513200 (.node 37828791000 (.node 37712394720 (.leaf 37413090000) .empty) (.leaf 37902861360)) (.node 38177979840 (.leaf 38061583560) (.leaf 38333174880))) (.node 39042637920 (.node 38912171760 (.leaf 38565967440) (.leaf 38931132240)) (.node 39341942640 (.leaf 39186747600) (.leaf 39445406000))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 62 7 32590958400) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 37406088720 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 62 7 32590958400) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 80280177120 (.node 79714823760 (.node 79615055520 (.node 79409650320 (.leaf 39574735200) .empty) (.leaf 79666787200)) (.node 79925445600 (.leaf 79725325680) (.leaf 80062733520))) (.node 80779018320 (.node 80609714640 (.leaf 80525062800) (.leaf 80662622040)) (.node 81011810880 (.leaf 80812274400) (.leaf 81037676720))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 62 7 32590958400) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 81554993520 (.node 81387860400 (.node 81344371680 (.node 81296335120 (.leaf 81244603440) .empty) (.leaf 81381540240)) (.node 81419197860 (.leaf 81399798480) (.leaf 81477396000))) (.node 82668746160 (.node 82175773680 (.leaf 81909725040) (.leaf 82408566240)) (.node 82925883040 (.leaf 82874151360) (.leaf 82973919600))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 62 7 32590958400) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 81167005920 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 62 7 32590958400) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 39497137680 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 62 7 32590958400) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 84270906720 (.node 83921717880 (.node 83784158640 (.node 83321829360 (.leaf 83184541440) .empty) (.leaf 83868810480)) (.node 84038114160 (.leaf 83953462320) (.leaf 84071370240))) (.node 84503699280 (.node 84348504240 (.leaf 84296772560) (.leaf 84426101760)) (.node 84603467520 (.leaf 84555430960) (.leaf 84640636080))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 62 7 32590958400) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 86443637280 (.node 85434869520 (.node 84814089360 (.node 84736491840 (.leaf 84678293700) .empty) (.leaf 85168820880)) (.node 86133247200 (.leaf 85667662080) (.leaf 86233015440))) (.node 87127906320 (.node 86676429840 (.leaf 86580925200) (.leaf 87043254480)) (.node 87212558160 (.leaf 87180813720) (.leaf 87297210000))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 62 7 32590958400) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 84646956240 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 62 7 32590958400) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 87899731920 (.node 87685197600 (.node 87555868400 (.node 87530002560 (.leaf 87330466080) .empty) (.leaf 87607600080)) (.node 87814526800 (.leaf 87762795120) (.leaf 87862563360))) (.node 88427916720 (.node 87937389540 (.leaf 87906052080) (.leaf 88073185200)) (.node 88926757920 (.leaf 88693965360) (.leaf 89231178960))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 62 7 32590958400) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 90556305840 (.node 90090720720 (.node 89871621840 (.node 89840021040 (.leaf 89492111280) .empty) (.leaf 89935525680)) (.node 90439909560 (.leaf 90387002160) (.leaf 90471654000))) (.node 90814964240 (.node 90589561920 (.leaf 90580810320) (.leaf 90789098400)) (.node 90944293440 (.leaf 90866695920) (.leaf 91021890960))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 62 7 32590958400) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 89392343040 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 62 7 32590958400) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 87321714480 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 62 7 32590958400) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 82984421520 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 62 7 32590958400) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 92185853760 (.node 91332281040 (.node 91165147920 (.node 91158827760 (.leaf 91121659200) .empty) (.leaf 91196485380)) (.node 91687012560 (.leaf 91653756480) (.leaf 91953061200))) (.node 93130717680 (.node 92651438880 (.node 92490274800 (.leaf 92444512160) .empty) (.leaf 92751207120)) (.node 93646098000 (.leaf 93194621520) (.leaf 93699005400))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 62 7 32590958400) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 94380755040 (.node 94125791760 (.node 94048194240 (.node 93970596720 (.leaf 93815401680) .empty) (.leaf 94074060080)) (.node 94280986800 (.leaf 94203389280) (.leaf 94332718480))) (.node 95212157040 (.node 94912852320 (.leaf 94424243760) (.leaf 94918103280)) (.node 95703608000 (.leaf 95444949600) (.leaf 95749370640))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 62 7 32590958400) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 93730749840 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 62 7 32590958400) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 97229692560 (.node 96905193840 (.node 96389813520 (.node 96201525420 (.leaf 96010302960) .empty) (.leaf 96453717360)) (.node 96989845680 (.leaf 96958101240) (.leaf 97074497520))) (.node 97462485120 (.node 97333155920 (.leaf 97307290080) (.leaf 97384887600)) (.node 97591814320 (.leaf 97540082640) (.leaf 97639850880))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 62 7 32590958400) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 99269398800 (.node 98704045440 (.node 98361703440 (.node 98177199120 (.leaf 98171948160) .empty) (.leaf 98471252880)) (.node 99008466480 (.leaf 98962703840) (.leaf 99169630560))) (.node 100164289680 (.node 99648909360 (.leaf 99460621260) (.leaf 99712813200)) (.node 100248941520 (.leaf 100217197080) (.leaf 100333593360))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 62 7 32590958400) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 97683339600 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 62 7 32590958400) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 95910534720 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 62 7 32590958400) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 101431044000 (.node 100721580960 (.node 100592251760 (.node 100566385920 (.leaf 100488788400) .empty) (.leaf 100643983440)) (.node 100898946720 (.leaf 100799178480) (.leaf 100942435440))) (.node 102267562320 (.node 101730348720 (.leaf 101620799280) (.leaf 101963141280)) (.node 102528494640 (.leaf 102514492080) (.leaf 102719717100))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 62 7 32590958400) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 104058274320 (.node 103747884240 (.node 103592689200 (.node 103508037360 (.leaf 103476292920) .empty) (.leaf 103722018400)) (.node 103851347600 (.leaf 103825481760) (.leaf 103980676800))) (.node 105222237120 (.node 104690139840 (.leaf 104523859440) (.leaf 104879895120)) (.node 105773587920 (.leaf 105526658160) (.leaf 105787590480))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 62 7 32590958400) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 102971909040 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 62 7 32590958400) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 107239772640 (.node 106981114240 (.node 106767133200 (.node 106735388760 (.leaf 106231004880) .empty) (.leaf 106851785040)) (.node 107084577600 (.leaf 107006980080) (.leaf 107110443440))) (.node 108481332960 (.node 107949235680 (.leaf 107317370160) (.leaf 108138990960)) (.node 109046686320 (.leaf 108785754000) (.leaf 109237908780))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 62 7 32590958400) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 110343673440 (.node 110110880880 (.node 109994484600 (.node 109878088320 (.leaf 109852222480) .empty) (.leaf 110026229040)) (.node 110227277160 (.leaf 110195532720) (.leaf 110266075920))) (.node 111175075440 (.node 110498868480 (.leaf 110369539280) (.leaf 110731661040)) (.node 111436007760 (.leaf 111208331520) (.leaf 111740428800))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 62 7 32590958400) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 109490100720 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 62 7 32590958400) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 105978812940 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 62 7 32590958400) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 100462922560 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 62 7 32590958400) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 91073622640 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 62 7 32590958400) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 34918884000 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 62 7 32590958400) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (62 * maximumGapScale : ℕ) 21
      (7 * (maximumGapScale / 10) : ℕ) 29797447680 =
      [0, 232792560, 232792560, 32823750960, 32823750960, 40273112880, 51214363200, 51214363200, 52378326000, 52378326000, 58896517680, 78218300160, 90323513280, 90323513280, 98936838000, 112904391600, 116396280000, 116396280000, 129432663360, 129432663360, 143400216960] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 62 7 29797447680 = 32590958400 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 62 7 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 62 7 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 62 7 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 62 7 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 62 7 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 62 7 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 62 7 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 62 7 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 62 7 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 62 7 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 62 7 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 62 7 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 62 7 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 62 7 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 62 7 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 62 7 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 62 7 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 62 7 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 62 7 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 62 7 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 62 7 20 phases = true := by
  decide +kernel

theorem exactSample_62_7 :
    ramseyMaxGap ((62 : ℕ) : ℝ) 21 (((7 : ℕ) : ℝ)/10) =
      ((32590958400 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 62 7 (by decide) 32590958400 29797447680 phases ?_ phasesBound witnessGap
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
