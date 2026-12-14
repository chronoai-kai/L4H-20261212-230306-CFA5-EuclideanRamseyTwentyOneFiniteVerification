import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 565353360 (.node 199536480 (.node 126977760 (.node 66512160 (.leaf 0) .empty) (.leaf 133024320)) (.node 206926720 (.leaf 203693490) (.leaf 465585120))) (.node 853572720 (.node 787913280 (.node 775975200 (.leaf 698377680) .empty) (.leaf 823727520)) (.node 989368380 (.leaf 931170240) (.leaf 1015822080))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 31 4 15247912680) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 1563035760 (.node 1298737440 (.node 1163962800 (.node 1150269120 (.leaf 1100473920) .empty) (.leaf 1280359080)) (.node 1422621200 (.leaf 1396755360) (.leaf 1551950400))) (.node 1862340480 (.node 1670628960 (.leaf 1571349780) (.leaf 1707145440)) (.node 1989318240 (.leaf 1928852640) (.leaf 1995364800))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 31 4 15247912680) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1064194560 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 31 4 15247912680) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 2686068000 (.node 2560718160 (.node 2327925600 (.node 2069267200 (.leaf 2066033970) .empty) (.leaf 2427693840)) (.node 2638315680 (.leaf 2614439520) (.leaf 2650253760))) (.node 2878162560 (.node 2793510720 (.leaf 2715913200) (.leaf 2851708860)) (.node 2962814400 (.leaf 2926535040) (.leaf 3026303280))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 31 4 15247912680) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 3724680960 (.node 3414290880 (.node 3259095840 (.node 3234591360 (.leaf 3207364160) .empty) (.leaf 3284961680)) (.node 3532969440 (.leaf 3425376240) (.leaf 3569485920))) (.node 3924217440 (.node 3851658720 (.leaf 3791193120) (.leaf 3857705280)) (.node 3931607680 (.leaf 3928374450) (.leaf 3996272280))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 31 4 15247912680) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 3142699560 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 31 4 15247912680) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 2061876960 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 31 4 15247912680) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 4714049340 (.node 4512594240 (.node 4476780000 (.node 4423058640 (.leaf 4190266080) .empty) (.leaf 4500656160)) (.node 4578253680 (.leaf 4548408480) (.leaf 4655851200))) (.node 5005040040 (.node 4825154880 (.leaf 4788875520) (.leaf 4888643760)) (.node 5096931840 (.leaf 5069704640) (.leaf 5121436320))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 31 4 15247912680) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 5793948160 (.node 5713999200 (.node 5431826400 (.node 5395309920 (.leaf 5287716720) .empty) (.leaf 5587021440)) (.node 5786557920 (.leaf 5720045760) (.leaf 5790714930))) (.node 6052606560 (.node 5858612760 (.leaf 5798651040) (.leaf 5915669760)) (.node 6339120480 (.leaf 6285399120) (.leaf 6362996640))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 31 4 15247912680) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 5276631360 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 31 4 15247912680) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 6867380520 (.node 6651216000 (.node 6576389820 (.node 6518191680 (.leaf 6440594160) .empty) (.leaf 6634587960)) (.node 6717728160 (.leaf 6687495360) (.leaf 6750984240))) (.node 7294166880 (.node 7032785760 (.leaf 6932045120) (.leaf 7150057200)) (.node 7576339680 (.leaf 7449361920) (.leaf 7578691120))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 31 4 15247912680) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 8165646720 (.node 7720953240 (.node 7656288640 (.node 7653055410 (.leaf 7648898400) .empty) (.leaf 7660991520)) (.node 7914947040 (.leaf 7778010240) (.leaf 8147739600))) (.node 8298370080 (.node 8225337120 (.leaf 8201460960) (.leaf 8237275200)) (.node 8438730300 (.leaf 8380532160) (.leaf 8513556480))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 31 4 15247912680) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 7582386240 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 31 4 15247912680) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 6374934720 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 31 4 15247912680) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 4053329280 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 31 4 15247912680) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 9311702400 (.node 8895126240 (.node 8729721000 (.node 8613324720 (.leaf 8580068640) .empty) (.leaf 8794385600)) (.node 9156507360 (.leaf 9012397680) (.leaf 9224405190))) (.node 9583293720 (.node 9511238880 (.node 9441031600 (.leaf 9438680160) .empty) (.leaf 9523332000)) (.node 9777287520 (.leaf 9640350720) (.leaf 10010080080))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 31 4 15247912680) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 10412176320 (.node 10242872640 (.node 10099615680 (.node 10087677600 (.leaf 10063801440) .empty) (.leaf 10160710560)) (.node 10375896960 (.leaf 10301070780) (.leaf 10398067680))) (.node 10592061480 (.node 10475665200 (.leaf 10442409120) (.leaf 10508921280)) (.node 10708457760 (.leaf 10656726080) (.leaf 10830980160))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 31 4 15247912680) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 10027987200 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 31 4 15247912680) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 11587896320 (.node 11303372080 (.node 11174042880 (.node 11086745670 (.leaf 11018847840) .empty) (.leaf 11225774560)) (.node 11385672480 (.leaf 11373579360) (.leaf 11445634200))) (.node 11950018080 (.node 11890327680 (.leaf 11872420560) (.leaf 11926141920)) (.node 12105213120 (.leaf 12023051040) (.leaf 12163411260))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 31 4 15247912680) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 12543410880 (.node 12359168640 (.node 12304749600 (.node 12274516800 (.leaf 12260408160) .empty) (.leaf 12338005680)) (.node 12454401960 (.leaf 12371261760) (.leaf 12519066560))) (.node 12881188320 (.node 12693320640 (.leaf 12570798240) (.leaf 12737078640)) (.node 13036383360 (.leaf 12949086150) (.leaf 13088115040))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 31 4 15247912680) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 12238237440 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 31 4 15247912680) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 10874738160 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 31 4 15247912680) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 13812358560 (.node 13716853920 (.node 13450236800 (.node 13307974680 (.leaf 13248012960) .empty) (.leaf 13657163520)) (.node 13752668160 (.leaf 13734761040) (.leaf 13788482400))) (.node 14025751740 (.node 13885391520 (.leaf 13851157320) (.leaf 13967553600)) (.node 14122748640 (.leaf 14100577920) (.leaf 14136857280))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 31 4 15247912680) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 14811426630 (.node 14405751360 (.node 14316742440 (.node 14233602240 (.leaf 14221509120) .empty) (.leaf 14381407040)) (.node 14629174560 (.leaf 14433138720) (.leaf 14743528800))) (.node 15110353440 (.node 14950455520 (.leaf 14898723840) (.leaf 15098260320)) (.node 15209113920 (.leaf 15170315160) (.leaf 15306110820))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 31 4 15247912680) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 14167090080 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 31 4 15247912680) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 15888092220 (.node 15615008640 (.node 15579194400 (.node 15519504000 (.leaf 15364308960) .empty) (.leaf 15597101520)) (.node 15674699040 (.leaf 15650822880) (.leaf 15829894080))) (.node 16029430560 (.node 15999197760 (.leaf 15985089120) (.leaf 16023887880)) (.node 16095942720 (.leaf 16083849600) (.leaf 16243747520))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 31 4 15247912680) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 16960600800 (.node 16673767110 (.node 16491515040 (.node 16450674240 (.leaf 16295479200) .empty) (.leaf 16605869280)) (.node 16788451680 (.leaf 16761064320) (.leaf 16812796000))) (.node 17071454400 (.node 17027112960 (.leaf 16972693920) (.leaf 17032655640)) (.node 17226649440 (.leaf 17168451300) (.leaf 17381844480))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 31 4 15247912680) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 16268091840 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 31 4 15247912680) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 15312577280 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 31 4 15247912680) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 13235919840 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 31 4 15247912680) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 8549835840 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 31 4 15247912680) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 35482487040 (.node 35229274080 (.node 35110595520 (.node 35074079040 (.leaf 17459442000) .empty) (.leaf 35209874700)) (.node 35358603280 (.leaf 35281005760) (.leaf 35384469120))) (.node 35680750560 (.node 35630955360 (.node 35617261680 (.leaf 35500865400) .empty) (.leaf 35643127520)) (.node 35765402400 (.leaf 35717029920) (.leaf 35791856100))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 31 4 15247912680) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 36574297760 (.node 36005249280 (.node 35957496960 (.node 35927651760 (.leaf 35921682720) .empty) (.leaf 35993311200)) (.node 36286540290 (.leaf 36215871120) (.leaf 36315639360))) (.node 36781224480 (.node 36654246720 (.leaf 36648200160) (.leaf 36714712320)) (.node 37014017040 (.leaf 36936419520) (.leaf 37072215180))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 31 4 15247912680) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 35850054240 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 31 4 15247912680) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 37627742880 (.node 37479602160 (.node 37363205880 (.node 37246809600 (.leaf 37143346240) .empty) (.leaf 37418340960)) (.node 37505468000 (.leaf 37493295840) (.leaf 37579370400))) (.node 37784023200 (.node 37654196580 (.leaf 37645882560) (.leaf 37712394720)) (.node 37819837440 (.leaf 37789992240) (.leaf 37855651680))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 31 4 15247912680) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 38601239040 (.node 38436638240 (.node 38148880770 (.node 38078211600 (.leaf 38013655680) .empty) (.leaf 38177979840)) (.node 38516587200 (.leaf 38510540640) (.leaf 38577052800))) (.node 38934555660 (.node 38798760000 (.leaf 38643564960) (.leaf 38876357520)) (.node 39005686720 (.leaf 38953955040) (.leaf 39109150080))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 31 4 15247912680) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 37867589760 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 31 4 15247912680) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 37091614560 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 31 4 15247912680) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 39574735200 (.node 39367808480 (.node 39341942640 (.node 39280681440 (.leaf 39264345120) .empty) (.leaf 39355636320)) (.node 39490083360 (.leaf 39441710880) (.leaf 39508223040))) (.node 39729930240 (.node 39652332720 (.leaf 39646363680) (.leaf 39682177920)) (.node 39940552080 (.leaf 39875996160) (.leaf 40011221250))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 31 4 15247912680) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 40796896140 (.node 40463579520 (.node 40378927680 (.node 40298978720 (.leaf 40079119080) .empty) (.leaf 40439393280)) (.node 40661100480 (.leaf 40505905440) (.leaf 40738698000))) (.node 41126685600 (.node 40971490560 (.leaf 40868027200) (.leaf 41087886840)) (.node 41216535360 (.leaf 41204283120) (.leaf 41304051360))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 31 4 15247912680) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 40040320320 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 31 4 15247912680) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 41802892560 (.node 41514673200 (.node 41472889920 (.node 41437075680 (.leaf 41370563520) .empty) (.leaf 41508704160)) (.node 41592270720 (.leaf 41544518400) (.leaf 41738336640))) (.node 42161319200 (.node 41902660800 (.leaf 41873561730) (.leaf 41941459560)) (.node 42258696480 (.leaf 42241268160) (.leaf 42301733760))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 31 4 15247912680) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 42950227320 (.node 42717434760 (.node 42601038480 (.node 42523440960 (.leaf 42368245920) .empty) (.leaf 42659236620)) (.node 42800574960 (.leaf 42730367680) (.leaf 42833831040))) (.node 43214764320 (.node 43078875840 (.leaf 42989026080) (.leaf 43166391840)) (.node 43299416160 (.leaf 43232904000) (.leaf 43335230400))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 31 4 15247912680) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 42325920000 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 31 4 15247912680) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 41352423840 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 31 4 15247912680) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 39225546360 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 31 4 15247912680) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 43803800040 (.node 43661537920 (.node 43454611200 (.node 43406858880 (.leaf 43377013680) .empty) (.leaf 43600677120)) (.node 43735902210 (.leaf 43665233040) (.leaf 43765001280))) (.node 44188260480 (.node 44121036960 (.node 44075391360 (.leaf 44023659680) .empty) (.leaf 44164074240)) (.node 44463378960 (.leaf 44230586400) (.leaf 44521577100))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 31 4 15247912680) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 45161756640 (.node 45014729760 (.node 44812567800 (.node 44696171520 (.leaf 44662915440) .empty) (.leaf 44851366560)) (.node 45077104800 (.leaf 45028732320) (.leaf 45095244480))) (.node 45307251990 (.node 45233385120 (.leaf 45197570880) (.leaf 45239354160)) (.node 45523878400 (.leaf 45316951680) (.leaf 45627341760))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 31 4 15247912680) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 44592708160 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 31 4 15247912680) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 46455048640 (.node 46050600960 (.node 45983377440 (.node 45937731840 (.leaf 45886000160) .empty) (.leaf 46026414720)) (.node 46325719440 (.leaf 46092926880) (.leaf 46383917580))) (.node 46674908280 (.node 46525255920 (.leaf 46503737280) (.leaf 46558512000)) (.node 46877070240 (.leaf 46713707040) (.leaf 46939445280))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 31 4 15247912680) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 47670743120 (.node 47169592470 (.node 47095725600 (.node 47059911360 (.leaf 47024097120) .empty) (.leaf 47101694640)) (.node 47489682240 (.leaf 47386218880) (.leaf 47528481000))) (.node 47888755200 (.node 47800072320 (.leaf 47748340640) (.leaf 47845717920)) (.node 47955267360 (.leaf 47912941440) (.leaf 48188059920))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 31 4 15247912680) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 46957584960 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 31 4 15247912680) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 45666140520 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 31 4 15247912680) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 48819925440 (.node 48537248760 (.node 48387596400 (.node 48366077760 (.leaf 48317389120) .empty) (.leaf 48420852480)) (.node 48801785760 (.leaf 48576047520) (.leaf 48812924160))) (.node 48964035120 (.node 48922251840 (.leaf 48886437600) (.leaf 48958066080)) (.node 49352022720 (.leaf 49031932950) (.leaf 49390821480))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 31 4 15247912680) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 50228418240 (.node 49934004120 (.node 49775281920 (.node 49751095680 (.leaf 49662412800) .empty) (.leaf 49817607840)) (.node 50108598540 (.leaf 50050400400) (.leaf 50179729600))) (.node 50748778080 (.node 50399589240 (.leaf 50249936880) (.leaf 50675264640)) (.node 50826375600 (.leaf 50784592320) (.leaf 50894273430))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 31 4 15247912680) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 49533083600 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 31 4 15247912680) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 51679948320 (.node 51447155760 (.node 51388957620 (.node 51317826560 (.leaf 51253161960) .empty) (.leaf 51395424080)) (.node 51613436160 (.leaf 51524753280) (.leaf 51637622400))) (.node 51970939020 (.node 51746460480 (.leaf 51722274240) (.leaf 51912740880)) (.node 52090758720 (.leaf 52042070080) (.leaf 52106734680))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 31 4 15247912680) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 53115502440 (.node 52688716080 (.node 52611118560 (.node 52575304320 (.leaf 52533521040) .empty) (.leaf 52646932800)) (.node 53076703680 (.leaf 52756613910) (.leaf 53109959760))) (.node 53387093760 (.node 53251298100 (.leaf 53180167040) (.leaf 53309496240)) (.node 53499962880 (.leaf 53475776640) (.leaf 53542288800))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 31 4 15247912680) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 52112277360 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 31 4 15247912680) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 51214363200 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 31 4 15247912680) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 48246258060 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 31 4 15247912680) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 43371044640 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 31 4 15247912680) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 17441534880 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 31 4 15247912680) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (31 * maximumGapScale : ℕ) 21
      (4 * (maximumGapScale / 10) : ℕ) 46674908280 =
      [0, 0, 3841077240, 9660891240, 12803590800, 14898723840, 17459442000, 19903763880, 23395652280, 24559615080, 25141596480, 27469522080, 28517088600, 29681051400, 30030240240, 32008977000, 47256889680, 47256889680, 60642461880, 65181916800, 68091823800] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 31 4 46674908280 = 15247912680 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 31 4 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 31 4 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 31 4 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 31 4 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 31 4 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 31 4 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 31 4 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 31 4 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 31 4 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 31 4 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 31 4 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 31 4 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 31 4 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 31 4 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 31 4 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 31 4 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 31 4 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 31 4 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 31 4 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 31 4 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 31 4 20 phases = true := by
  decide +kernel

theorem exactSample_31_4 :
    ramseyMaxGap ((31 : ℕ) : ℝ) 21 (((4 : ℕ) : ℝ)/10) =
      ((15247912680 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 31 4 (by decide) 15247912680 46674908280 phases ?_ phasesBound witnessGap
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
