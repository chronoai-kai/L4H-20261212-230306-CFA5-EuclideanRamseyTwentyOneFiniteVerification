import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 805820400 (.node 369729360 (.node 232792560 (.node 66512160 (.leaf 13693680) .empty) (.leaf 349188840)) (.node 656051760 (.leaf 465585120) (.leaf 725765040))) (.node 1163962800 (.node 931170240 (.leaf 831402000) (.leaf 1081800720)) (.node 1629547920 (.leaf 1596291840) (.leaf 1862340480))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 60 89 32125373280) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 3126071520 (.node 2444321880 (.node 2345832720 (.leaf 2327925600) (.leaf 2361181680)) (.node 2645370000 (.leaf 2560718160) (.leaf 2793510720))) (.node 3491888400 (.node 3320357040 (.leaf 3259095840) (.leaf 3322584720)) (.node 3885845040 (.leaf 3724680960) (.leaf 3890961360))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 60 89 32125373280) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 2017535520 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 60 89 32125373280) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 9854885040 (.node 9332865360 (.node 4578253680 (.leaf 4423058640) (.leaf 4655851200)) (.node 9699690000 (.leaf 9544494960) (.leaf 9777287520))) (.node 10671701040 (.node 10043336160 (.leaf 10010080080) (.leaf 10045894320)) (.node 11174042880 (.leaf 10941250320) (.leaf 11539859760))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 60 89 32125373280) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 12676613040 (.node 11999398320 (.node 11639628000 (.leaf 11573115840) (.leaf 11872420560)) (.node 12415603200 (.leaf 12105213120) (.leaf 12570798240))) (.node 13102895520 (.node 13069639440 (.leaf 12803590800) (.leaf 13090104720)) (.node 13342689360 (.leaf 13269175920) (.leaf 13353827760))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 60 89 32125373280) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 11550092400 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 60 89 32125373280) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 4190266080 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 60 89 32125373280) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 14898723840 (.node 14630117040 (.node 13734761040 (.leaf 13501968480) (.leaf 14599419120)) (.node 14665931280 (.leaf 14632675200) (.leaf 14821126320))) (.node 15286711440 (.node 15053918880 (.leaf 14976321360) (.leaf 15131516400)) (.node 15364308960 (.leaf 15343146000) (.leaf 15597101520))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 60 89 32125373280) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 16802145360 (.node 16195710960 (.node 16162454880 (.leaf 16062686640) (.leaf 16170129360)) (.node 16446109680 (.leaf 16295479200) (.leaf 16761064320))) (.node 17514216720 (.node 17158181040 (.leaf 16993856880) (.leaf 17226649440)) (.node 17692234560 (.leaf 17537039520) (.leaf 17710141680))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 60 89 32125373280) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 16020360720 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 60 89 32125373280) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 19222014240 (.node 18157819680 (.node 17925027120 (.leaf 17808630840) (.leaf 18023045040)) (.node 18686893680 (.leaf 18623404800) (.leaf 19088989920))) (.node 19554575040 (.node 19255270320 (.leaf 19250154000) (.leaf 19364108400)) (.node 19903763880 (.leaf 19787367600) (.leaf 19942562640))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 60 89 32125373280) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 20785050000 (.node 20408147760 (.node 20175355200 (.leaf 20097757680) (.leaf 20252952720)) (.node 20694033360 (.leaf 20485745280) (.leaf 20754352080))) (.node 21353426640 (.node 20951330400 (.leaf 20790166320) (.leaf 21184122960)) (.node 21549939840 (.leaf 21416915520) (.leaf 21882500640))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 60 89 32125373280) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 20020160160 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 60 89 32125373280) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 17725490640 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 60 89 32125373280) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 13385572200 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 60 89 32125373280) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 23512048560 (.node 22580878320 (.node 22314829680 (.node 22294364400 (.leaf 22115293200) .empty) (.leaf 22348085760)) (.node 22813670880 (.leaf 22707856080) (.leaf 23079719520))) (.node 24326822520 (.node 23844609360 (.leaf 23834376720) (.leaf 24210426240)) (.node 24609499200 (.leaf 24443218800) (.leaf 24662317680))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 60 89 32125373280) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 25529584080 (.node 25141596480 (.node 25018353360 (.leaf 24908803920) (.leaf 25063998960)) (.node 25296791520 (.leaf 25219194000) (.leaf 25374389040))) (.node 26139278880 (.node 25730424720 (.leaf 25607181600) (.leaf 26051603760)) (.node 26421955560 (.leaf 26305559280) (.leaf 26538351840))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 60 89 32125373280) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 24697174320 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 60 89 32125373280) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 28400692320 (.node 27935107200 (.node 27236729520 (.leaf 26914401360) (.leaf 27669058560)) (.node 28045377360 (.leaf 28040922000) (.leaf 28167899760))) (.node 28718136720 (.node 28454413680 (.leaf 28433948400) (.leaf 28633484880)) (.node 29099070000 (.leaf 28866277440) (.leaf 29198838240))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 60 89 32125373280) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 30495825360 (.node 29996984160 (.node 29963728080 (.leaf 29564655120) (.leaf 29994426000)) (.node 30263032800 (.leaf 30030240240) (.leaf 30340630320))) (.node 30806215440 (.node 30651020400 (.leaf 30573422880) (.leaf 30728617920)) (.node 30961410480 (.leaf 30845014200) (.leaf 31194203040))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 60 89 32125373280) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 29331862560 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 60 89 32125373280) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 26904168720 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 60 89 32125373280) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 32125373280 (.node 31526763840 (.node 31493507760 (.leaf 31426995600) (.leaf 31498624080)) (.node 31659788160 (.leaf 31534438320) (.leaf 32061884400))) (.node 33023287440 (.node 32725733040 (.leaf 32590958400) (.leaf 32878525680)) (.node 33056543520 (.leaf 33038636400) (.leaf 33234561360))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 60 89 32125373280) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 34578648720 (.node 33987713760 (.node 33754921200 (.leaf 33590597040) (.leaf 33946632720)) (.node 34453298880 (.leaf 34051202640) (.leaf 34553067120))) (.node 34728417360 (.node 34619579280 (.leaf 34586323200) (.leaf 34686091440)) (.node 35151676560 (.leaf 34918884000) (.leaf 35268072840))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 60 89 32125373280) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 33522128640 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 60 89 32125373280) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 35927651760 (.node 35617261680 (.node 35405632080 (.leaf 35396721360) (.leaf 35462066640)) (.node 35772456720 (.leaf 35694859200) (.leaf 35850054240))) (.node 36149358960 (.node 36116102880 (.leaf 36082846800) (.leaf 36118661040)) (.node 37014017040 (.leaf 36781224480) (.leaf 37246809600))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 60 89 32125373280) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 38177979840 (.node 37658673360 (.node 37479602160 (.leaf 37394950320) (.leaf 37645882560)) (.node 37945187280 (.leaf 37679138640) (.leaf 38072165040))) (.node 38876357520 (.node 38643564960 (.leaf 38333174880) (.leaf 38749379760)) (.node 39198685680 (.leaf 39175662240) (.leaf 39208918320))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 60 89 32125373280) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 37363205880 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 60 89 32125373280) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 35384469120 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 60 89 32125373280) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 31384669680 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 60 89 32125373280) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 22030641360 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 60 89 32125373280) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 40971490560 (.node 40583502960 (.node 40077077040 (.node 39973808160 (.leaf 39807527760) .empty) (.leaf 40505905440)) (.node 40816295520 (.leaf 40738698000) (.leaf 40893893040))) (.node 41415912720 (.node 41094733680 (.leaf 41049088080) (.leaf 41204283120)) (.node 41503587840 (.leaf 41450769360) (.leaf 41669868240))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 60 89 32125373280) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 42601038480 (.node 42242896080 (.node 41902660800 (.leaf 41806805040) (.leaf 42162840720)) (.node 42278710320 (.leaf 42268477680) (.leaf 42368245920))) (.node 43299416160 (.node 43033367520 (.leaf 42748065360) (.leaf 43066623600)) (.node 43765001280 (.leaf 43454611200) (.leaf 43782908400))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 60 89 32125373280) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 41786264520 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 60 89 32125373280) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 44928964080 (.node 44230586400 (.node 43997793840 (.leaf 43881397560) (.leaf 44082445680)) (.node 44696171520 (.leaf 44563147200) (.leaf 44759660400))) (.node 45627341760 (.node 45322920720 (.leaf 45161756640) (.leaf 45328037040)) (.node 46015329360 (.leaf 45860134320) (.leaf 46092926880))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 60 89 32125373280) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 47428421040 (.node 46857816720 (.node 46558512000 (.leaf 46325719440) (.leaf 46748978640)) (.node 47024097120 (.leaf 46862933040) (.leaf 47426193360))) (.node 48103408080 (.node 47622706560 (.leaf 47489682240) (.leaf 47955267360)) (.node 48304456200 (.leaf 48188059920) (.leaf 48387596400))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 60 89 32125373280) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 46170524400 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 60 89 32125373280) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 43798257360 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 60 89 32125373280) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 49817607840 (.node 49119230160 (.node 48576047520 (.leaf 48420852480) (.leaf 48886437600)) (.node 49310941680 (.leaf 49152486240) (.leaf 49666977360))) (.node 50023013040 (.node 49942957680 (.leaf 49917376080) (.leaf 49950632160)) (.node 50092726320 (.leaf 50050400400) (.leaf 50099409360))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 60 89 32125373280) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 51291960720 (.node 50769941040 (.node 50515985520 (.leaf 50379048720) (.leaf 50748778080)) (.node 51136765680 (.leaf 50981570640) (.leaf 51214363200))) (.node 52378326000 (.node 51480411840 (.leaf 51447155760) (.leaf 51482970000)) (.node 52727514840 (.leaf 52611118560) (.leaf 52843911120))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 60 89 32125373280) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 50283192960 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 60 89 32125373280) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 54007873920 (.node 53309496240 (.node 53010191520 (.leaf 52987168080) (.leaf 53022982320)) (.node 53542288800 (.leaf 53436474000) (.leaf 53852678880))) (.node 54527180400 (.node 54240666480 (.leaf 54113688720) (.leaf 54506715120)) (.node 54573227280 (.leaf 54539971200) (.leaf 54706251600))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 60 89 32125373280) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 56335799520 (.node 56067192720 (.node 54939044160 (.leaf 54822647880) (.leaf 55171836720)) (.node 56103006960 (.leaf 56069750880) (.leaf 56258202000))) (.node 56801384640 (.node 56568592080 (.leaf 56413397040) (.leaf 56780221680)) (.node 57266969760 (.leaf 57034177200) (.leaf 57450753360))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 60 89 32125373280) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 54779765040 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 60 89 32125373280) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 52976935440 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 60 89 32125373280) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 48402945360 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 60 89 32125373280) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 58239221040 (.node 57632786640 (.node 57599530560 (.node 57527149680 (.leaf 57499762320) .empty) (.leaf 57607205040)) (.node 57883185360 (.leaf 57732554880) (.leaf 58198140000))) (.node 58974115200 (.node 58595256720 (.leaf 58430932560) (.leaf 58663725120)) (.node 59147217360 (.leaf 59129310240) (.leaf 59162566320))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 60 89 32125373280) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 60687229680 (.node 59927456160 (.node 59446754640 (.leaf 59362102800) (.leaf 59594895360)) (.node 60123969360 (.leaf 60060480480) (.leaf 60526065600))) (.node 61224443280 (.node 60801184080 (.leaf 60692346000) (.leaf 60991650720)) (.node 61379638320 (.leaf 61340839560) (.leaf 61457235840))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 60 89 32125373280) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 59245706520 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 60 89 32125373280) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 62388406080 (.node 61922820960 (.node 61690028400 (.leaf 61612430880) (.leaf 61845223440)) (.node 62222125680 (.leaf 62131109040) (.leaf 62227242000))) (.node 62987015520 (.node 62790502320 (.leaf 62621198640) (.leaf 62853991200)) (.node 63552368880 (.leaf 63467717040) (.leaf 63731440080))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 60 89 32125373280) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 64802097360 (.node 64095551520 (.node 63785161440 (.leaf 63767254320) (.leaf 64017954000)) (.node 64250746560 (.leaf 64144931760) (.leaf 64516795200))) (.node 65647501920 (.node 65271452400 (.leaf 64949124240) (.leaf 65281685040)) (.node 65763898200 (.leaf 65743357680) (.leaf 65880294480))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 60 89 32125373280) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 63751905360 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 60 89 32125373280) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 61534833360 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 60 89 32125373280) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 66733867200 (.node 66455429040 (.node 66134250000 (.leaf 66099393360) (.leaf 66345879600)) (.node 66578672160 (.leaf 66501074640) (.leaf 66656269680))) (.node 67509842400 (.node 66966659760 (.leaf 66811464720) (.leaf 67044257280)) (.node 67742634960 (.leaf 67576354560) (.leaf 67975427520))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 60 89 32125373280) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 69871024080 (.node 69372182880 (.node 68673805200 (.leaf 68351477040) (.leaf 69106134240)) (.node 69482453040 (.leaf 69477997680) (.leaf 69604975440))) (.node 70155212400 (.node 69904280160 (.leaf 69891489360) (.leaf 70070560560)) (.node 70303353120 (.leaf 70186956840) (.leaf 70536145680))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 60 89 32125373280) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 68341244400 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 60 89 32125373280) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 71777706000 (.node 71434059840 (.node 71400803760 (.leaf 71001730800) (.leaf 71431501680)) (.node 71622510960 (.leaf 71467315920) (.leaf 71700108480))) (.node 72144530640 (.node 71932901040 (.leaf 71855303520) (.leaf 72088096080)) (.node 72165693600 (.leaf 72153441360) (.leaf 72282089880))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 60 89 32125373280) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 73498960080 (.node 72930583440 (.node 72821745360 (.leaf 72631278720) (.leaf 72864071280)) (.node 72971514000 (.leaf 72963839520) (.leaf 73096863840))) (.node 74315601360 (.node 73959565680 (.leaf 73562448960) (.leaf 74028034080)) (.node 74475712080 (.leaf 74460363120) (.leaf 74493619200))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 60 89 32125373280) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 72398486160 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 60 89 32125373280) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 70768938240 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 60 89 32125373280) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 66046574880 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 60 89 32125373280) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 57457436400 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 60 89 32125373280) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 39574735200 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 60 89 32125373280) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (60 * maximumGapScale : ℕ) 21
      (89 * (maximumGapScale / 10) : ℕ) 25374389040 =
      [0, 0, 4655851200, 6052606560, 6052606560, 7449361920, 7449361920, 16761064320, 16761064320, 48886437600, 48886437600, 53542288800, 53542288800, 64250746560, 64250746560, 79615055520, 79615055520, 93582609120, 93582609120, 125707982400, 125707982400] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 60 89 25374389040 = 32125373280 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 60 89 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 60 89 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 60 89 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 60 89 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 60 89 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 60 89 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 60 89 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 60 89 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 60 89 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 60 89 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 60 89 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 60 89 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 60 89 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 60 89 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 60 89 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 60 89 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 60 89 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 60 89 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 60 89 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 60 89 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 60 89 20 phases = true := by
  decide +kernel

theorem exactSample_60_89 :
    ramseyMaxGap ((60 : ℕ) : ℝ) 21 (((89 : ℕ) : ℝ)/10) =
      ((32125373280 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 60 89 (by decide) 32125373280 25374389040 phases ?_ phasesBound witnessGap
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
