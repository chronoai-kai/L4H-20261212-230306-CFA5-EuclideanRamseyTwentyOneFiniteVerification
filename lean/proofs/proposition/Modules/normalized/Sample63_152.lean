import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 1396755360 (.node 669278610 (.node 465585120 (.leaf 0) (.leaf 602521920)) (.node 931170240 (.leaf 698377680) (.leaf 1163962800))) (.node 2095133040 (.node 1745944200 (.leaf 1504198080) (.leaf 1862340480)) (.node 2327925600 (.leaf 2153331180) .empty)))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 63 152 34220506320) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 3545609760 (.node 3142699560 (.node 2542811040 (.leaf 2539555200) (.leaf 2560718160)) (.node 3259095840 (.leaf 3229996770) .empty)) (.node 3957473520 (.node 3608284680 (.leaf 3555377280) (.leaf 3724680960)) (.node 4306662360 (.leaf 4190266080) .empty)))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 63 152 34220506320) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 2355312960 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 63 152 34220506320) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 5703417720 (.node 5121436320 (.node 4655851200 (.leaf 4584222720) (.leaf 4714049340)) (.node 5660534880 (.leaf 5587021440) .empty)) (.node 6285399120 (.node 5819814000 (.leaf 5723958240) (.leaf 6052606560)) (.node 6625634400 (.leaf 6518191680) .empty)))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 63 152 34220506320) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 7449361920 (.node 6983776800 (.node 6867380520 (.leaf 6750984240) (.leaf 6959272320)) (.node 7274767500 (.leaf 7216569360) .empty)) (.node 7682154480 (.node 7660991520 (.leaf 7476749280) (.leaf 7664247360)) (.node 8380532160 (.leaf 8264135880) .empty)))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 63 152 34220506320) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 6645169440 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 63 152 34220506320) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 4571199360 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 63 152 34220506320) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 9835485660 (.node 9311702400 (.node 9078909840 (.leaf 8846117280) (.leaf 9229540320)) (.node 9705659040 (.leaf 9428098680) (.leaf 9777287520))) (.node 10744272000 (.node 10242872640 (.leaf 10010080080) (.leaf 10708457760)) (.node 10824854040 (.leaf 10750783680) .empty)))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 63 152 34220506320) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 11872420560 (.node 11406835440 (.node 11174042880 (.leaf 10982331360) (.leaf 11319538230)) (.node 11766605760 (.leaf 11639628000) .empty)) (.node 12570798240 (.node 12338005680 (.leaf 12105213120) (.leaf 12396203820)) (.node 12785683680 (.leaf 12782427840) .empty)))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 63 152 34220506320) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 10941250320 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 63 152 34220506320) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 13967553600 (.node 13798249920 (.node 13385572200 (.leaf 13379446080) (.leaf 13501968480)) (.node 13880256390 (.leaf 13824296640) .empty)) (.node 14827095360 (.node 14433138720 (.leaf 14350976640) (.leaf 14678183520)) (.node 14956921980 (.leaf 14898723840) .empty)))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 63 152 34220506320) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 16295479200 (.node 15946290360 (.node 15865708320 (.leaf 15364308960) (.leaf 15872220000)) (.node 16103767680 (.leaf 16062686640) .empty)) (.node 16888042080 (.node 16528271760 (.leaf 16440974550) (.leaf 16761064320)) (.node 17459442000 (.leaf 17226649440) .empty)))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 63 152 34220506320) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 15131516400 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 63 152 34220506320) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 12803590800 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 63 152 34220506320) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 8676813600 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 63 152 34220506320) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 18507008520 (.node 17907120000 (.node 17856558720 (.leaf 17692234560) (.leaf 17903864160)) (.node 18157819680 (.leaf 17925027120) (.leaf 18274215960))) (.node 19088989920 (.node 18945732960 (.leaf 18623404800) (.leaf 19001692710)) (.node 19609349760 (.leaf 19554575040) .empty)))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 63 152 34220506320) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 21067726680 (.node 20485745280 (.node 20078358300 (.leaf 20020160160) (.leaf 20252952720)) (.node 20993656320 (.leaf 20987144640) .empty)) (.node 21562410870 (.node 21184122960 (.leaf 21098357280) (.leaf 21416915520)) (.node 22009478400 (.leaf 21882500640) .empty)))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 63 152 34220506320) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 19977834240 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 63 152 34220506320) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 23279256000 (.node 22813670880 (.node 22397094720 (.leaf 22348085760) (.leaf 22639076460)) (.node 23046463440 (.leaf 22977995040) .empty)) (.node 24083448480 (.node 23744841120 (.leaf 23628444840) (.leaf 24067169280)) (.node 24676011360 (.leaf 24210426240) .empty)))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 63 152 34220506320) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 51764600160 (.node 51621750180 (.node 25105782240 (.leaf 25099270560) (.leaf 25607181600)) (.node 51751576800 (.leaf 51679948320) .empty)) (.node 52145533440 (.node 51974002080 (.leaf 51912740880) (.leaf 52029137160)) (.node 52378326000 (.leaf 52364632320) .empty)))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 63 152 34220506320) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 24730786080 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 63 152 34220506320) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 22025757600 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 63 152 34220506320) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 54007873920 (.node 53105802750 (.node 52790189760 (.leaf 52780422240) (.leaf 53076703680)) (.node 53542288800 (.leaf 53272739520) (.leaf 53796244320))) (.node 54473459040 (.node 54182468340 (.leaf 54117423360) (.leaf 54240666480)) (.node 54831601440 (.leaf 54589855320) .empty)))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 63 152 34220506320) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 56568592080 (.node 55666520910 (.node 55404629280 (.leaf 55171836720) (.leaf 55637421840)) (.node 56335799520 (.leaf 55870214400) .empty)) (.node 57034177200 (.node 56801384640 (.leaf 56743186500) (.leaf 56886036480)) (.node 57486068640 (.leaf 57150573480) .empty)))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 63 152 34220506320) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 54939044160 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 63 152 34220506320) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 58950239040 (.node 58198140000 (.node 57901858560 (.leaf 57732554880) (.leaf 57911626080)) (.node 58663725120 (.leaf 58227239070) .empty)) (.node 59362102800 (.node 59238859680 (.leaf 59129310240) (.leaf 59303904660)) (.node 59692913280 (.leaf 59594895360) .empty)))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 63 152 34220506320) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 60758858160 (.node 60060480480 (.node 59953037760 (.leaf 59827687920) (.leaf 59975828640)) (.node 60526065600 (.leaf 60293273040) .empty)) (.node 61922820960 (.node 61457235840 (.leaf 60991650720) (.leaf 61690028400)) (.node 62155613520 (.leaf 62007472800) .empty)))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 63 152 34220506320) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 59711291640 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 63 152 34220506320) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 57499762320 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 63 152 34220506320) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 52611118560 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 63 152 34220506320) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 17517640140 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 63 152 34220506320) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 64071675360 (.node 62853991200 (.node 62621198640 (.leaf 62388406080) (.leaf 62744441760)) (.node 63319576320 (.leaf 63033062400) (.leaf 63785161440))) (.node 64716331680 (.node 64250746560 (.leaf 64081442880) (.leaf 64483539120)) (.node 64949124240 (.leaf 64832727960) .empty)))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 63 152 34220506320) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 66345879600 (.node 65647501920 (.node 65240114940 (.leaf 65181916800) (.leaf 65414709360)) (.node 66316780530 (.leaf 66113087040) .empty)) (.node 67128909120 (.node 66811464720 (.leaf 66578672160) (.leaf 67044257280)) (.node 67393446120 (.leaf 67151700000) .empty)))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 63 152 34220506320) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 65097264960 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 63 152 34220506320) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 68710561920 (.node 67865878080 (.node 67742634960 (.leaf 67509842400) (.leaf 67800833100)) (.node 68441012640 (.leaf 67975427520) .empty)) (.node 69202879200 (.node 68906597760 (.leaf 68877498690) (.leaf 69193111680)) (.node 69604975440 (.leaf 69372182880) .empty)))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 63 152 34220506320) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 70768938240 (.node 70231724640 (.node 70070560560 (.leaf 69954164280) (.leaf 70218701280)) (.node 70361551260 (.leaf 70303353120) .empty)) (.node 71467315920 (.node 71371460160 (.leaf 71234523360) (.leaf 71438216850)) (.node 71932901040 (.leaf 71700108480) .empty)))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 63 152 34220506320) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 69618669120 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 63 152 34220506320) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 67411824480 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 63 152 34220506320) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 73562448960 (.node 72864071280 (.node 72514882440 (.leaf 72273136320) (.leaf 72631278720)) (.node 73096863840 (.leaf 72922269420) (.leaf 73308493440))) (.node 74324315520 (.node 74028034080 (.leaf 73998935010) (.leaf 74314548000)) (.node 74726411760 (.leaf 74493619200) .empty)))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 63 152 34220506320) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 75424789440 (.node 75191996880 (.node 75075600600 (.leaf 74959204320) (.leaf 75130735680)) (.node 75353160960 (.leaf 75340137600) .empty)) (.node 76429473120 (.node 75890374560 (.leaf 75482987580) (.leaf 76355959680)) (.node 76492896480 (.leaf 76472355960) .empty)))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 63 152 34220506320) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 74740105440 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 63 152 34220506320) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 77414107680 (.node 77054337360 (.node 76821544800 (.leaf 76588752240) (.leaf 76937941080)) (.node 77394572640 (.leaf 77287129920) .empty)) (.node 78043705740 (.node 77752715040 (.leaf 77636318760) (.leaf 77985507600)) (.node 78245687520 (.leaf 78218300160) .empty)))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 63 152 34220506320) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 79847848080 (.node 79149470400 (.node 78451092720 (.leaf 78433185600) (.leaf 79033074120)) (.node 79615055520 (.leaf 79445751840) .empty)) (.node 80461573920 (.node 80080640640 (.leaf 79998478560) (.leaf 80197036920)) (.node 80546225760 (.leaf 80474597280) .empty)))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 63 152 34220506320) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 78429929760 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 63 152 34220506320) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 76559653170 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 63 152 34220506320) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 72165693600 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 63 152 34220506320) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 82175773680 (.node 81513210240 (.node 81011810880 (.leaf 80779018320) (.leaf 81477396000)) (.node 81710188560 (.leaf 81593792280) (.leaf 81942981120))) (.node 82641358800 (.node 82516008960 (.leaf 82408566240) (.leaf 82535544000)) (.node 82849646880 (.leaf 82757755080) .empty)))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 63 152 34220506320) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 83572529040 (.node 83367123840 (.node 83165142060 (.leaf 83106943920) (.leaf 83339736480)) (.node 83554621920 (.leaf 83551366080) .empty)) (.node 84567188160 (.node 84154510440 (.leaf 84148384320) (.leaf 84270906720)) (.node 84736491840 (.leaf 84649194630) .empty)))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 63 152 34220506320) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 82874151360 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 63 152 34220506320) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 86598832320 (.node 85725860220 (.node 85596033600 (.leaf 85202076960) (.leaf 85667662080)) (.node 86133247200 (.leaf 85900454640) .empty)) (.node 86831624880 (.node 86641158240 (.leaf 86634646560) (.leaf 86715228600)) (.node 87064417440 (.leaf 86872705920) .empty)))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 63 152 34220506320) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 88461172800 (.node 87995587680 (.node 87530002560 (.leaf 87297210000) (.leaf 87656980320)) (.node 88286578380 (.leaf 88228380240) .empty)) (.node 88693965360 (.node 88672802400 (.leaf 88625496960) (.leaf 88676058240)) (.node 89275946760 (.leaf 88926757920) .empty)))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 63 152 34220506320) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 87209912790 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 63 152 34220506320) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 85119914880 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 63 152 34220506320) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 90847296540 (.node 90323513280 (.node 89770630950 (.leaf 89714671200) (.leaf 89857928160)) (.node 90746772480 (.leaf 90568558080) (.leaf 90789098400))) (.node 91756082880 (.node 91254683520 (.leaf 91021890960) (.leaf 91603872360)) (.node 91836664920 (.leaf 91762594560) .empty)))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 63 152 34220506320) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 92778416640 (.node 92331349110 (.node 91994142240 (.leaf 91953061200) (.leaf 92185853760)) (.node 92651438880 (.leaf 92418646320) .empty)) (.node 93408014700 (.node 93117024000 (.leaf 92794695840) (.leaf 93349816560)) (.node 93746933280 (.leaf 93582609120) .empty)))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 63 152 34220506320) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 91867295520 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 63 152 34220506320) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 94892067270 (.node 94397383080 (.node 93815401680 (.leaf 93797494560) (.leaf 94048194240)) (.node 94836107520 (.leaf 94513779360) .empty)) (.node 95868208800 (.node 95444949600 (.leaf 94979364480) (.leaf 95499724320)) (.node 96143327280 (.leaf 95968732860) .empty)))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 63 152 34220506320) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 97772875200 (.node 97074497520 (.node 96884030880 (.leaf 96877519200) (.leaf 96958101240)) (.node 97307290080 (.leaf 97252515360) .empty)) (.node 98287469280 (.node 97916132160 (.leaf 97899852960) (.leaf 98238460320)) (.node 98936838000 (.leaf 98704045440) .empty)))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 63 152 34220506320) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 96376119840 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 63 152 34220506320) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 93794238720 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 63 152 34220506320) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 89392343040 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 63 152 34220506320) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 80604423900 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 63 152 34220506320) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 62272009800 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 63 152 34220506320) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (63 * maximumGapScale : ℕ) 21
      (152 * (maximumGapScale / 10) : ℕ) 91953061200 =
      [0, 10941250320, 19321782480, 29797447680, 45394549200, 79615055520, 79615055520, 81011810880, 88461172800, 90090720720, 92651438880, 107550162720, 114533939520, 115697902320, 119422583280, 122216094000, 133390136880, 136882025280, 138977158320, 139675536000, 145029764880] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 63 152 91953061200 = 34220506320 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 63 152 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 63 152 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 63 152 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 63 152 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 63 152 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 63 152 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 63 152 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 63 152 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 63 152 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 63 152 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 63 152 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 63 152 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 63 152 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 63 152 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 63 152 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 63 152 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 63 152 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 63 152 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 63 152 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 63 152 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 63 152 20 phases = true := by
  decide +kernel

theorem exactSample_63_152 :
    ramseyMaxGap ((63 : ℕ) : ℝ) 21 (((152 : ℕ) : ℝ)/10) =
      ((34220506320 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 63 152 (by decide) 34220506320 91953061200 phases ?_ phasesBound witnessGap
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
