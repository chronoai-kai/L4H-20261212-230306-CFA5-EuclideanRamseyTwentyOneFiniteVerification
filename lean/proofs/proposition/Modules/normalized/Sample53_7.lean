import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 1008767760 (.node 483492240 (.node 387987600 (.node 365816880 (.leaf 232792560) .empty) (.leaf 465585120)) (.node 770006160 (.leaf 640179540) (.leaf 867681360))) (.node 1507025520 (.node 1248614640 (.node 1163962800 (.leaf 1030938480) .empty) (.leaf 1328286960)) (.node 1681279600 (.leaf 1513151640) (.leaf 1696060080))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 53 7 26072766720) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 2706213510 (.node 2361181680 (.node 2067745680 (.node 2017535520 (.leaf 1939938000) .empty) (.leaf 2095133040)) (.node 2660486400 (.leaf 2386123740) (.leaf 2687695920))) (.node 3456074160 (.node 2974571600 (.leaf 2959791120) (.leaf 3026303280)) (.node 3624912720 (.leaf 3491888400) (.leaf 3647083440))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 53 7 26072766720) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1862340480 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 53 7 26072766720) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 4507710480 (.node 4267863600 (.node 4029102000 (.node 3899275380 (.leaf 3742588080) .empty) (.leaf 4126777200)) (.node 4319595280 (.leaf 4290034320) (.leaf 4423058640))) (.node 4955155920 (.node 4772247480 (.leaf 4741616880) (.leaf 4940375440)) (.node 5199033840 (.leaf 5121436320) (.leaf 5276631360))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 53 7 26072766720) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 6233667440 (.node 5946791760 (.node 5781015240 (.node 5620277520 (.leaf 5354228880) .empty) (.leaf 5919582240)) (.node 6066300240 (.leaf 5965309350) (.leaf 6218886960))) (.node 6906179280 (.node 6715170000 (.leaf 6285399120) (.leaf 6750984240)) (.node 7001683920 (.leaf 6983776800) (.leaf 7158371220))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 53 7 26072766720) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 5326841520 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 53 7 26072766720) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 3724680960 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 53 7 26072766720) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 8380532160 (.node 7682154480 (.node 7549130160 (.node 7526959440 (.leaf 7385873040) .empty) (.leaf 7578691120)) (.node 8031343320 (.leaf 8000712720) (.leaf 8214251760))) (.node 8824954320 (.node 8585937360 (.node 8535727200 (.leaf 8458129680) .empty) (.leaf 8613324720)) (.node 9040111080 (.leaf 8879373360) (.leaf 9178678080))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 53 7 26072766720) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 10260779760 (.node 9974265840 (.node 9492763280 (.node 9325396080 (.leaf 9224405190) .empty) (.leaf 9544494960)) (.node 10165275120 (.leaf 10010080080) (.leaf 10242872640))) (.node 10644968880 (.node 10508921280 (.leaf 10417467060) (.leaf 10592061480)) (.node 10808226000 (.leaf 10786055280) (.leaf 10837786960))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 53 7 26072766720) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 9205887600 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 53 7 26072766720) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 12299206920 (.node 11872420560 (.node 11473347600 (.node 11290439160 (.leaf 11235304080) .empty) (.leaf 11794823040)) (.node 12131078960 (.leaf 12084050160) (.leaf 12138469200))) (.node 12584491920 (.node 12464983440 (.leaf 12437773920) (.leaf 12483501030)) (.node 12803590800 (.leaf 12751859120) (.leaf 12946847760))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 53 7 26072766720) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 14067321840 (.node 13519875600 (.node 13424370960 (.node 13323950640 (.leaf 13269175920) .empty) (.leaf 13501968480)) (.node 13768017120 (.leaf 13676562900) (.leaf 13904064720))) (.node 14549535000 (.node 14200346160 (.leaf 14096882800) (.leaf 14494399920)) (.node 14869624770 (.leaf 14732443440) (.leaf 15053918880))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 53 7 26072766720) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 13233361680 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 53 7 26072766720) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 10941250320 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 53 7 26072766720) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 7288197840 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 53 7 26072766720) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 16492457520 (.node 15724079280 (.node 15397565040 (.node 15390174800 (.leaf 15343146000) .empty) (.leaf 15558302760)) (.node 16062686640 (.leaf 15843587760) (.leaf 16205943600))) (.node 16761064320 (.node 16683466800 (.node 16583046480 (.leaf 16528271760) .empty) (.leaf 16727808240)) (.node 16838661840 (.leaf 16778971440) (.leaf 16935658740))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 53 7 26072766720) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 18028490480 (.node 17459442000 (.node 17326417680 (.node 17163160560 (.leaf 17027112960) .empty) (.leaf 17355978640)) (.node 17808630840 (.leaf 17728991280) (.leaf 17991539280))) (.node 18602241840 (.node 18313014720 (.leaf 18128720610) (.leaf 18390612240)) (.node 18656660880 (.leaf 18649270640) (.leaf 18817398600))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 53 7 26072766720) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 16993856880 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 53 7 26072766720) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 20097757680 (.node 19942562640 (.node 19751553360 (.node 19465039440 (.leaf 19321782480) .empty) (.leaf 19842142320)) (.node 20020160160 (.leaf 19986904080) (.leaf 20041323120))) (.node 20422256400 (.node 20252952720 (.leaf 20194754580) (.leaf 20286208800)) (.node 20585513520 (.leaf 20581601040) (.leaf 20615074480))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 53 7 26072766720) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 21915756720 (.node 21387816450 (.node 21250635120 (.node 21067726680 (.leaf 20988087120) .empty) (.leaf 21287586320)) (.node 21649708080 (.leaf 21572110560) (.leaf 21861337680))) (.node 22437621360 (.node 22076494440 (.leaf 21960098160) (.leaf 22244622400)) (.node 22724135280 (.leaf 22580878320) (.leaf 22930067160))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 53 7 26072766720) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 20718537840 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 53 7 26072766720) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 18985526560 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 53 7 26072766720) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 23545304640 (.node 23300418960 (.node 23245999920 (.node 23201658480 (.leaf 23101238160) .empty) (.leaf 23279256000)) (.node 23453850420 (.leaf 23356853520) (.leaf 23512048560))) (.node 23874170320 (.node 23840696880 (.leaf 23681352240) (.leaf 23844609360)) (.node 24326822520 (.leaf 24222678480) (.leaf 24546682160))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 53 7 26072766720) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 25335590280 (.node 25120433520 (.node 24967002060 (.node 24908803920 (.leaf 24831206400) .empty) (.leaf 25063998960)) (.node 25174852560 (.leaf 25141596480) (.leaf 25219194000))) (.node 25983231120 (.node 25696717200 (.leaf 25503718240) (.leaf 25839974160)) (.node 26344358040 (.leaf 26269745040) (.leaf 26460754320))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 53 7 26072766720) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 24646912290 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 53 7 26072766720) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 27099792720 (.node 26771144400 (.node 26615949360 (.node 26559514800 (.leaf 26538351840) .empty) (.leaf 26712946260)) (.node 26848741920 (.leaf 26804400480) (.leaf 26940448080))) (.node 27839251440 (.node 27481774320 (.leaf 27133266160) (.leaf 27805778000)) (.node 28090302240 (.leaf 27906008130) (.leaf 28134643680))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 53 7 26072766720) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 29099070000 (.node 28433948400 (.node 28379529360 (.node 28323094800 (.leaf 28226097900) .empty) (.leaf 28400692320)) (.node 28594686120 (.leaf 28478289840) (.leaf 28955813040))) (.node 58751022330 (.node 58482664240 (.leaf 58430932560) (.leaf 58497444720)) (.node 58796749440 (.leaf 58769539920) (.leaf 59071112100))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 53 7 26072766720) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 28167899760 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 53 7 26072766720) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 26505095760 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 53 7 26072766720) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 23010649200 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 53 7 26072766720) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 15131516400 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 53 7 26072766720) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 59944084200 (.node 59517297840 (.node 59389490160 (.node 59362102800 (.leaf 59155176080) .empty) (.leaf 59439700320)) (.node 59775956240 (.leaf 59594895360) (.leaf 59827687920))) (.node 60293273040 (.node 60128948880 (.node 60112212160 (.leaf 59950210320) .empty) (.leaf 60208621200)) (.node 60426297360 (.leaf 60400715760) (.leaf 60448468080))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 53 7 26072766720) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 61741760080 (.node 61091418960 (.node 60973743600 (.node 60817056300 (.leaf 60687229680) .empty) (.leaf 61069248240)) (.node 61224443280 (.leaf 61137146070) (.leaf 61457235840))) (.node 62155613520 (.node 62028635760 (.leaf 61756540560) (.leaf 62055845280)) (.node 62414271920 (.leaf 62330207940) (.leaf 62621198640))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 53 7 26072766720) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 60589554480 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 53 7 26072766720) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 63467717040 (.node 63203180040 (.node 63086783760 (.node 62853991200 (.leaf 62776393680) .empty) (.leaf 63184801680)) (.node 63386088480 (.leaf 63371308000) (.leaf 63388044720))) (.node 63707563920 (.node 63659811600 (.leaf 63552368880) (.leaf 63685393200)) (.node 64076152140 (.leaf 63946325520) (.leaf 64127503440))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 53 7 26072766720) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 65287731600 (.node 64716331680 (.node 64396241910 (.node 64350514800 (.leaf 64328344080) .empty) (.leaf 64483539120)) (.node 65000855920 (.leaf 64906798320) (.leaf 65015636400))) (.node 65673367760 (.node 65414709360 (.leaf 65314941120) (.leaf 65589303780)) (.node 65957892000 (.leaf 65880294480) (.leaf 66035489520))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 53 7 26072766720) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 64232839440 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 53 7 26072766720) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 62698796160 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 53 7 26072766720) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 66811464720 (.node 66630403840 (.node 66443897520 (.node 66345879600 (.leaf 66190684560) .empty) (.leaf 66462275880)) (.node 66647140560 (.leaf 66645184320) (.leaf 66726812880))) (.node 67386599280 (.node 66966659760 (.node 66944489040 (.leaf 66918907440) .empty) (.leaf 67205421360)) (.node 67587439920 (.leaf 67471043640) (.leaf 67609610640))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 53 7 26072766720) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 68932463600 (.node 68274732240 (.node 68165894160 (.node 67975427520 (.leaf 67742634960) .empty) (.leaf 68259951760)) (.node 68673805200 (.leaf 68546827440) (.leaf 68848399620))) (.node 69604975440 (.node 69372182880 (.leaf 69216987840) (.leaf 69449780400)) (.node 69721371720 (.leaf 69678488880) (.leaf 69891489360))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 53 7 26072766720) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 67655337750 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 53 7 26072766720) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 70846535760 (.node 70225755600 (.node 70178003280 (.node 70070560560 (.leaf 69985908720) .empty) (.leaf 70203584880)) (.node 70645695120 (.leaf 70464517200) (.leaf 70730139480))) (.node 71234523360 (.node 70914433590 (.leaf 70868706480) (.leaf 71001730800)) (.node 71424990000 (.leaf 71385153840) (.leaf 71519047600))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 53 7 26072766720) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 72708876240 (.node 72198949680 (.node 72107495460 (.node 71932901040 (.leaf 71805923280) .empty) (.leaf 72191559440)) (.node 72476083680 (.leaf 72282089880) (.leaf 72631278720))) (.node 73150585200 (.node 72937584720 (.leaf 72864071280) (.leaf 72980467560)) (.node 73245004560 (.leaf 73163376000) (.leaf 73437099120))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 53 7 26072766720) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 71533828080 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 53 7 26072766720) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 69904280160 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 53 7 26072766720) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 66113087040 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 53 7 26072766720) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 74260826640 (.node 73989235320 (.node 73821107360 (.node 73723613040 (.leaf 73484851440) .empty) (.leaf 73904790960)) (.node 74127802320 (.leaf 74105631600) (.leaf 74173529430))) (.node 74778143440 (.node 74644249680 (.node 74493619200 (.leaf 74416021680) .empty) (.leaf 74684085840)) (.node 75191996880 (.leaf 74792923920) (.leaf 75366591300))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 53 7 26072766720) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 76504100400 (.node 76172176080 (.node 75967972080 (.node 75890374560 (.leaf 75458045520) .empty) (.leaf 76123167120)) (.node 76409681040 (.leaf 76239563400) (.leaf 76422471840))) (.node 76743947280 (.node 76696194960 (.leaf 76559653170) (.leaf 76721776560)) (.node 77248331160 (.leaf 77080203200) (.leaf 77364727440))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 53 7 26072766720) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 75450655280 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 53 7 26072766720) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 78642804240 (.node 78037239280 (.node 77903345520 (.node 77752715040 (.leaf 77675117520) .empty) (.leaf 77943181680)) (.node 78451092720 (.leaf 78052019760) (.leaf 78625687140))) (.node 79227067920 (.node 78717141360 (.leaf 78709751120) (.leaf 79149470400)) (.node 79431271920 (.leaf 79382262960) (.leaf 79498659240))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 53 7 26072766720) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 80779018320 (.node 80003043120 (.node 79818749010 (.node 79763196240 (.leaf 79681567680) .empty) (.leaf 79955290800)) (.node 80507427000 (.leaf 80339299040) (.leaf 80675554960))) (.node 81202277520 (.node 81011810880 (.leaf 80934213360) (.leaf 81162441360)) (.node 81311115600 (.leaf 81296335120) (.leaf 81710188560))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 53 7 26072766720) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 79668776880 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 53 7 26072766720) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 77519922480 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 53 7 26072766720) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 82927872720 (.node 82486163760 (.node 81976237200 (.node 81968846960 (.leaf 81901900080) .empty) (.leaf 82408566240)) (.node 82665863280 (.leaf 82641358800) (.leaf 82757755080))) (.node 83214386640 (.node 83022292080 (.leaf 82940663520) (.leaf 83077844850)) (.node 83766522840 (.leaf 83262138960) (.leaf 83934650800))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 53 7 26072766720) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 85227942800 (.node 84620095560 (.node 84461373360 (.node 84270906720 (.leaf 84193309200) .empty) (.leaf 84570211440)) (.node 85143878820 (.leaf 84969284400) (.leaf 85160995920))) (.node 86016850920 (.node 85900454640 (.leaf 85235333040) (.leaf 85924959120)) (.node 86336940690 (.leaf 86186968560) (.leaf 86521234800))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 53 7 26072766720) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 84038114160 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 53 7 26072766720) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 87530002560 (.node 87230697840 (.node 87025618680 (.node 86831624880 (.leaf 86657030460) .empty) (.leaf 87193746640)) (.node 87339535920 (.leaf 87297210000) (.leaf 87452405040))) (.node 88228380240 (.node 87829307280 (.leaf 87720469200) (.leaf 88034386440)) (.node 88420091760 (.leaf 88402974660) (.leaf 88487038640))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 53 7 26072766720) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 89916126300 (.node 89596036530 (.node 89159550480 (.node 88873036560 (.leaf 88538770320) .empty) (.leaf 89446064400)) (.node 89824672080 (.leaf 89780330640) (.leaf 89832062320))) (.node 90556305840 (.node 90284714520 (.leaf 90090720720) (.leaf 90489793680)) (.node 90711500880 (.leaf 90598631760) (.leaf 90789098400))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 53 7 26072766720) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 88494428880 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 53 7 26072766720) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 86572966480 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 53 7 26072766720) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 81884782980 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 53 7 26072766720) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 73462680720 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 53 7 26072766720) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 59096054160 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 53 7 26072766720) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (53 * maximumGapScale : ℕ) 21
      (7 * (maximumGapScale / 10) : ℕ) 22580878320 =
      [0, 6983776800, 6983776800, 8846117280, 8846117280, 34918884000, 34918884000, 40971490560, 47955267360, 47955267360, 52611118560, 52611118560, 71700108480, 85202076960, 85202076960, 93117024000, 93117024000, 99169630560, 104756652000, 104756652000, 111274843680] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 53 7 22580878320 = 26072766720 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 53 7 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 53 7 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 53 7 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 53 7 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 53 7 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 53 7 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 53 7 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 53 7 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 53 7 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 53 7 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 53 7 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 53 7 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 53 7 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 53 7 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 53 7 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 53 7 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 53 7 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 53 7 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 53 7 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 53 7 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 53 7 20 phases = true := by
  decide +kernel

theorem exactSample_53_7 :
    ramseyMaxGap ((53 : ℕ) : ℝ) 21 (((7 : ℕ) : ℝ)/10) =
      ((26072766720 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 53 7 (by decide) 26072766720 22580878320 phases ?_ phasesBound witnessGap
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
