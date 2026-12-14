import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 1681279600 (.node 931170240 (.node 734191920 (.node 665121600 (.leaf 465585120) .empty) (.leaf 825355440)) (.node 1396755360 (.leaf 1267426160) (.leaf 1474352880))) (.node 2427693840 (.node 1844433360 (.leaf 1798851600) (.leaf 1862340480)) (.node 2593974240 (.leaf 2560718160) (.leaf 2760254640))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 64 9 32280568320) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 3672949280 (.node 3092815440 (.node 3026303280 (.node 2954674800 (.leaf 2926535040) .empty) (.leaf 3050807760)) (.node 3414290880 (.leaf 3259095840) (.leaf 3569485920))) (.node 4042125360 (.node 3879876000 (.leaf 3724680960) (.leaf 4012248240)) (.node 4395671280 (.leaf 4112668560) (.leaf 4655851200))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 64 9 32280568320) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 2793510720 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 64 9 32280568320) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 6034699440 (.node 5587021440 (.node 5121436320 (.node 5015621520 (.leaf 4924458000) .empty) (.leaf 5457692240)) (.node 5871545680 (.leaf 5664618960) (.leaf 5989117680))) (.node 6962613840 (.node 6750984240 (.leaf 6617959920) (.leaf 6950520720)) (.node 7116801120 (.leaf 6983776800) (.leaf 7144940880))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 64 9 32280568320) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 8202514320 (.node 7604556960 (.node 7283081520 (.leaf 7241073840) (.leaf 7449361920)) (.node 7914947040 (.leaf 7759752000) (.leaf 8070142080))) (.node 9045653760 (.node 8585937360 (.leaf 8302934640) (.leaf 8846117280)) (.node 9205887600 (.leaf 9114724080) (.leaf 9311702400))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 64 9 32280568320) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 7216569360 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 64 9 32280568320) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 4855387680 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 64 9 32280568320) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 10941250320 (.node 10179383760 (.node 9854885040 (.node 9777287520 (.leaf 9647958320) .empty) (.leaf 10061811760)) (.node 10242872640 (.leaf 10224965520) (.leaf 10892241360))) (.node 11307067200 (.node 11152879920 (.leaf 11140786800) (.leaf 11174042880)) (.node 11473347600 (.leaf 11406835440) (.leaf 11639628000))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 64 9 32280568320) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 13235919840 (.node 12260408160 (.node 12105213120 (.node 11950018080 (.leaf 11846554720) .empty) (.leaf 12194748720)) (.node 13036383360 (.leaf 12776203440) (.leaf 13159626480))) (.node 13568480640 (.node 13396153680 (.leaf 13304990160) (.leaf 13501968480)) (.node 13967553600 (.leaf 13838224400) (.leaf 14045151120))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 64 9 32280568320) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 11794823040 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 64 9 32280568320) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 15497333280 (.node 15131516400 (.node 14898723840 (.node 14415231600 (.leaf 14369649840) .empty) (.leaf 15082507440)) (.node 15343146000 (.leaf 15331052880) (.leaf 15364308960))) (.node 15985089120 (.node 15663613680 (.leaf 15597101520) (.leaf 15829894080)) (.node 16036820800 (.leaf 15996174480) (.leaf 16062686640))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 64 9 32280568320) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 17692234560 (.node 17149051920 (.node 16385014800 (.leaf 16295479200) (.leaf 16966469520)) (.node 17495256240 (.leaf 17349892560) (.leaf 17586419760))) (.node 18157819680 (.node 17821563760 (.leaf 17758746720) (.leaf 18028490480)) (.node 18559915920 (.leaf 18235417200) (.leaf 18605497680))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 64 9 32280568320) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 16140284160 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 64 9 32280568320) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 14252077840 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 64 9 32280568320) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 9378214560 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 64 9 32280568320) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 20020160160 (.node 19554575040 (.node 19521318960 (.node 19321782480 (.leaf 19088989920) .empty) (.leaf 19533412080)) (.node 19787367600 (.leaf 19687599360) (.leaf 19853879760))) (.node 20227086880 (.node 20175355200 (.leaf 20123623520) (.leaf 20186440560)) (.node 20330550240 (.leaf 20252952720) (.leaf 20485745280))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 64 9 32280568320) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 22011829840 (.node 21804903120 (.node 21540158640 (.node 21339318000 (.leaf 20575280880) .empty) (.leaf 21685522320)) (.node 21923581680 (.leaf 21882500640) (.leaf 21949012800))) (.node 22750182000 (.node 22348085760 (.leaf 22218756560) (.leaf 22425683280)) (.node 23279256000 (.leaf 22923941040) (.leaf 23655305520))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 64 9 32280568320) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 20506908240 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 64 9 32280568320) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 24376706640 (.node 24044145840 (.node 23877865440 (.node 23744841120 (.leaf 23723678160) .empty) (.leaf 23977633680)) (.node 24313889600 (.leaf 24210426240) (.leaf 24365621280))) (.node 24697174320 (.node 24520816320 (.leaf 24443218800) (.leaf 24676011360)) (.node 25141596480 (.leaf 24765546960) (.leaf 25529584080))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 64 9 32280568320) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 26538351840 (.node 26113847760 (.node 25995169200 (.leaf 25875788400) (.leaf 26072766720)) (.node 26202095920 (.leaf 26139278880) (.leaf 26409022640))) (.node 27081534480 (.node 26615949360 (.leaf 26575108560) (.leaf 26940448080)) (.node 27845571600 (.leaf 27469522080) (.leaf 27901851120))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 64 9 32280568320) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 25730424720 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 64 9 32280568320) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 23711585040 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 64 9 32280568320) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 28633484880 (.node 28400692320 (.node 28234411920 (.node 28167899760 (.leaf 28090302240) .empty) (.leaf 28245497280)) (.node 28555887360 (.leaf 28504155680) (.leaf 28566972720))) (.node 28955813040 (.node 28866277440 (.leaf 28711082400) (.leaf 28887440400)) (.node 30066054480 (.leaf 29719850160) (.leaf 30185435280))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 64 9 32280568320) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 30765374640 (.node 30599288720 (.node 30329544960 (.leaf 30304113840) (.leaf 30392362000)) (.node 30687536880 (.leaf 30662105760) (.leaf 30728617920))) (.node 31659788160 (.node 31130714160 (.leaf 30806215440) (.leaf 31271800560)) (.node 32104210320 (.leaf 32035837680) (.leaf 32280568320))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 64 9 32280568320) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 30263032800 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 64 9 32280568320) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 65699233600 (.node 65330057520 (.node 32590958400 (.node 32435763360 (.leaf 32424678000) .empty) (.leaf 65259514320)) (.node 65492306880 (.leaf 65359934640) (.leaf 65647501920))) (.node 66113087040 (.node 65782276560 (.leaf 65743357680) (.leaf 65802696960)) (.node 66345879600 (.leaf 66279367440) (.leaf 66417508080))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 64 9 32280568320) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 67509842400 (.node 66811464720 (.node 66611928240 (.leaf 66578672160) (.leaf 66778208640)) (.node 67277049840 (.leaf 66944489040) (.leaf 67483976560))) (.node 67897830000 (.node 67573331280 (.leaf 67527749520) (.leaf 67690903280)) (.node 68441012640 (.leaf 67975427520) (.leaf 68546827440))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 64 9 32280568320) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 66445647840 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 64 9 32280568320) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 32358165840 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 64 9 32280568320) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 27913944240 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 64 9 32280568320) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 18733674960 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 64 9 32280568320) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 69837768000 (.node 69520323600 (.node 69449780400 (.node 69372182880 (.leaf 68906597760) .empty) (.leaf 69497532720)) (.node 69682572960 (.leaf 69550200720) (.leaf 69786036320))) (.node 69992963040 (.node 69933623760 (.leaf 69889499680) (.leaf 69972542640)) (.node 70469633520 (.leaf 70303353120) (.leaf 70536145680))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 64 9 32280568320) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 71700108480 (.node 71134755120 (.node 70968474720 (.node 70802194320 (.leaf 70768938240) .empty) (.leaf 71001730800)) (.node 71467315920 (.leaf 71234523360) (.leaf 71674242640))) (.node 72088096080 (.node 71763597360 (.leaf 71718015600) (.leaf 71881169360)) (.node 72737093520 (.leaf 72165693600) (.leaf 72897327360))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 64 9 32280568320) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 70607774160 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 64 9 32280568320) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 74028034080 (.node 73687798800 (.node 73623710160 (.node 73562448960 (.leaf 73229888160) .empty) (.leaf 73640046480)) (.node 73872839040 (.leaf 73710589680) (.leaf 73976302400))) (.node 74684085840 (.node 74183229120 (.leaf 74123889840) (.leaf 74507312880)) (.node 74798040240 (.leaf 74726411760) (.leaf 74959204320))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 64 9 32280568320) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 75908281680 (.node 75424789440 (.node 75191996880 (.leaf 75158740800) (.leaf 75325021200)) (.node 75864508720 (.leaf 75657582000) (.leaf 75890374560))) (.node 76743947280 (.node 76278362160 (.leaf 76071435440) (.leaf 76355959680)) (.node 77087593440 (.leaf 76927359600) (.leaf 77287129920))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 64 9 32280568320) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 74992460400 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 64 9 32280568320) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 73096863840 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 64 9 32280568320) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 78218300160 (.node 77900855760 (.node 77830312560 (.node 77813976240 (.leaf 77752715040) .empty) (.leaf 77878064880)) (.node 78063105120 (.leaf 77907910080) (.leaf 78166568480))) (.node 78874351920 (.node 78373495200 (.leaf 78314155920) (.leaf 78697578960)) (.node 78988306320 (.leaf 78916677840) (.leaf 79149470400))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 64 9 32280568320) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 80468628240 (.node 79847848080 (.node 79515287280 (.node 79382262960 (.leaf 79349006880) .empty) (.leaf 79615055520)) (.node 80080640640 (.leaf 80054774800) (.leaf 80261701520))) (.node 81465143760 (.node 80958089520 (.leaf 80934213360) (.leaf 81117625680)) (.node 81610420320 (.leaf 81477396000) (.leaf 81942981120))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 64 9 32280568320) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 79182726480 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 64 9 32280568320) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 83271268080 (.node 82563761280 (.node 82253371200 (.node 82098176160 (.leaf 82091121840) .empty) (.leaf 82408566240)) (.node 83064618000 (.leaf 82887845040) (.leaf 83178572400))) (.node 83572529040 (.node 83372992560 (.leaf 83339736480) (.leaf 83539272960)) (.node 83805321600 (.leaf 83705553360) (.leaf 83871833760))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 64 9 32280568320) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 85307891760 (.node 84658894320 (.node 84270906720 (.leaf 84245040880) (.leaf 84451967600)) (.node 85124479440 (.leaf 84736491840) (.leaf 85148355600))) (.node 86133247200 (.node 85667662080 (.leaf 85655409840) (.leaf 85800686400)) (.node 86281387920 (.leaf 86258597040) (.leaf 86288442240))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 64 9 32280568320) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 84038114160 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 64 9 32280568320) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 82068330960 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 64 9 32280568320) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 77420154240 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 64 9 32280568320) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 87530002560 (.node 87078111120 (.node 86676429840 (.node 86598832320 (.leaf 86443637280) .empty) (.leaf 86754027360)) (.node 87368838480 (.leaf 87254884080) (.leaf 87461534160))) (.node 87895819440 (.node 87729539040 (.leaf 87563258640) (.leaf 87762795120)) (.node 88062099840 (.leaf 87995587680) (.leaf 88228380240))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 64 9 32280568320) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 89990952480 (.node 89314745520 (.node 88849160400 (.node 88642233680 (.leaf 88461172800) .empty) (.leaf 89306577360)) (.node 89392343040 (.leaf 89338621680) (.leaf 89857928160))) (.node 90478708320 (.node 90448863120 (.leaf 90323513280) (.leaf 90471654000)) (.node 90633903360 (.leaf 90530440000) (.leaf 90789098400))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 64 9 32280568320) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 88435306960 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 64 9 32280568320) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 92418646320 (.node 92035223280 (.node 91753524720 (.node 91651800240 (.leaf 91445150160) .empty) (.leaf 91953061200)) (.node 92185853760 (.leaf 92086085520) (.leaf 92252365920))) (.node 93039426480 (.node 92651438880 (.leaf 92625573040) (.leaf 92832499760)) (.node 93505011600 (.leaf 93496843440) (.leaf 93528887760))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 64 9 32280568320) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 94720706080 (.node 94617242720 (.node 94181218560 (.leaf 94048194240) (.leaf 94513779360)) (.node 94661920080 (.leaf 94639129200) (.leaf 94668974400))) (.node 95635416240 (.node 94979364480 (.leaf 94824169440) (.leaf 95056962000)) (.node 96143327280 (.leaf 95842066320) (.leaf 96225489360))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 64 9 32280568320) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 93582609120 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 64 9 32280568320) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 90866695920 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 64 9 32280568320) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 97719153840 (.node 96841704960 (.node 96608912400 (.node 96442632000 (.leaf 96376119840) .empty) (.leaf 96815839120)) (.node 97148010960 (.leaf 97022765840) (.leaf 97695277680))) (.node 98704045440 (.node 98238460320 (.leaf 97772875200) (.leaf 98371484640)) (.node 98829395280 (.leaf 98807508800) (.leaf 98852186160))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 64 9 32280568320) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 100466617680 (.node 99635215680 (.node 99169630560 (.leaf 99014435520) (.leaf 99247228080)) (.node 100333593360 (.leaf 99825682320) (.leaf 100415755440))) (.node 100799178480 (.node 100592251760 (.leaf 100566385920) (.leaf 100632898080)) (.node 101031971040 (.leaf 101006105200) (.leaf 101131739280))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 64 9 32280568320) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 98859240480 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 64 9 32280568320) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 103204701600 (.node 102739116480 (.node 101963141280 (.node 101909419920 (.leaf 101772674640) .empty) (.leaf 102583921440)) (.node 102997774880 (.leaf 102894311520) (.leaf 103049506560))) (.node 104015948400 (.node 103437494160 (.leaf 103359896640) (.leaf 103879203120)) (.node 104606021520 (.leaf 104523859440) (.leaf 104656883760))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 64 9 32280568320) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 105455029680 (.node 105155724960 (.node 104823164160 (.leaf 104782517840) (.leaf 104989444560)) (.node 105222237120 (.leaf 105196371280) (.leaf 105322005360))) (.node 106541394960 (.node 106099686000 (.leaf 105962940720) (.leaf 106153407360)) (.node 106929382560 (.leaf 106774187520) (.leaf 107084577600))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 64 9 32280568320) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 104756652000 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 64 9 32280568320) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 101338277040 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 64 9 32280568320) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 96276351600 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 64 9 32280568320) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 86340173920 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 64 9 32280568320) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 68707061280 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 64 9 32280568320) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (64 * maximumGapScale : ℕ) 21
      (9 * (maximumGapScale / 10) : ℕ) 20175355200 =
      [0, 931170240, 2483120640, 34763688960, 34763688960, 35694859200, 51835143360, 52145533440, 52223130960, 54085471440, 69604975440, 94436181840, 95677742160, 99324825600, 100255995840, 101497556160, 119888168400, 120508948560, 126716750160, 128579090640, 144719374800] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 64 9 20175355200 = 32280568320 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 64 9 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 64 9 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 64 9 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 64 9 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 64 9 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 64 9 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 64 9 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 64 9 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 64 9 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 64 9 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 64 9 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 64 9 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 64 9 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 64 9 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 64 9 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 64 9 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 64 9 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 64 9 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 64 9 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 64 9 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 64 9 20 phases = true := by
  decide +kernel

theorem exactSample_64_9 :
    ramseyMaxGap ((64 : ℕ) : ℝ) 21 (((9 : ℕ) : ℝ)/10) =
      ((32280568320 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 64 9 (by decide) 32280568320 20175355200 phases ?_ phasesBound witnessGap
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
