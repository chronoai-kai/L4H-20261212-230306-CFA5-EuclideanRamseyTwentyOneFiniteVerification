import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 517316800 (.node 258658400 (.node 145495350 (.node 136936800 (.leaf 0) .empty) (.leaf 232792560)) (.node 387987600 (.leaf 332560800) (.leaf 465585120))) (.node 775975200 (.node 581981400 (.leaf 537213600) (.leaf 665121600)) (.node 872972100 (.leaf 831402000) (.leaf 931170240))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 29 70 15597101520) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 1481407200 (.node 1330243200 (.node 1163962800 (.node 1074427200 (.leaf 1058148000) .empty) (.leaf 1309458150)) (.node 1396755360 (.leaf 1357956600) (.leaf 1432569600))) (.node 1662804000 (.node 1551950400 (.leaf 1513151640) (.leaf 1629547920)) (.node 1862340480 (.leaf 1745944200) (.leaf 1904666400))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 29 70 15597101520) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 958557600 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 29 70 15597101520) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 2560718160 (.node 2327925600 (.node 2036934900 (.node 2017535520 (.leaf 1995364800) .empty) (.leaf 2172730560)) (.node 2464862400 (.leaf 2450448000) (.leaf 2521919400))) (.node 2793510720 (.node 2660486400 (.leaf 2586584000) (.leaf 2715913200)) (.node 2865139200 (.leaf 2845242400) (.leaf 2909907000))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 29 70 15597101520) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 3362559200 (.node 3200897700 (.node 3103900800 (.node 3063060000 (.leaf 2974571600) .empty) (.leaf 3159327600)) (.node 3286483200 (.leaf 3259095840) (.leaf 3325608000))) (.node 3658168800 (.node 3402352800 (.leaf 3386073600) (.leaf 3491888400)) (.node 3724680960 (.leaf 3685882200) (.leaf 3809332800))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 29 70 15597101520) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 2962814400 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 29 70 15597101520) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 1969783200 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 29 70 15597101520) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 4345461120 (.node 4138534400 (.node 4073869800 (.node 3990729600 (.leaf 3957473520) .empty) (.leaf 4108104000)) (.node 4297708800 (.leaf 4190266080) (.leaf 4323290400))) (.node 4834922400 (.node 4489570800 (.leaf 4364860500) (.leaf 4655851200)) (.node 4867480800 (.leaf 4849845000) (.leaf 4888643760))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 29 70 15597101520) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 5487253200 (.node 5173168000 (.node 5043838800 (.node 4988412000 (.leaf 4929724800) .empty) (.leaf 5092337250)) (.node 5302497200 (.leaf 5290740000) (.leaf 5431826400))) (.node 5690484800 (.node 5587021440 (.leaf 5528823300) (.leaf 5653533600)) (.node 5730278400 (.leaf 5713999200) (.leaf 5819814000))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 29 70 15597101520) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 4914509600 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 29 70 15597101520) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 6436029600 (.node 6207801600 (.node 6052606560 (.node 6013807800 (.leaf 6003597600) .empty) (.leaf 6137258400)) (.node 6267492000 (.leaf 6256300050) (.leaf 6318655200))) (.node 6673386720 (.node 6616209600 (.leaf 6518191680) (.leaf 6625634400)) (.node 6725118400 (.leaf 6692786100) (.leaf 6817496400))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 29 70 15597101520) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 7449361920 (.node 7257650400 (.node 7195406400 (.node 7177770600 (.leaf 7162848000) .empty) (.leaf 7216569360)) (.node 7371764400 (.leaf 7316337600) (.leaf 7420262850))) (.node 7648898400 (.node 7604556960 (.leaf 7501093600) (.leaf 7618665600)) (.node 7856748900 (.leaf 7759752000) (.leaf 7889081200))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 29 70 15597101520) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 6983776800 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 29 70 15597101520) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 5986094400 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 29 70 15597101520) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 3879876000 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 29 70 15597101520) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 8341733400 (.node 8079271200 (.node 8041924800 (.node 8018410400 (.leaf 7981459200) .empty) (.leaf 8058204000)) (.node 8264135880 (.leaf 8147739600) (.leaf 8277068800))) (.node 8595417600 (.node 8535727200 (.leaf 8380532160) (.leaf 8584225650)) (.node 8846117280 (.leaf 8646580800) (.leaf 8900892000))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 29 70 15597101520) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 9556747200 (.node 9490773600 (.node 9145422000 (.node 9100072800 (.leaf 9053044000) .empty) (.leaf 9311702400)) (.node 9523332000 (.leaf 9505696200) (.leaf 9544494960))) (.node 9932482560 (.node 9748188450 (.leaf 9644263200) (.leaf 9777287520)) (.node 9976824000 (.leaf 9946591200) (.leaf 10027987200))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 29 70 15597101520) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 9020711700 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 29 70 15597101520) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 10669659000 (.node 10346336000 (.node 10242872640 (.node 10184674500 (.leaf 10169359200) .empty) (.leaf 10309384800)) (.node 10475665200 (.leaf 10407196800) (.leaf 10604994400))) (.node 10974506400 (.node 10863652800 (.leaf 10708457760) (.leaf 10923343200)) (.node 11018847840 (.leaf 11004739200) (.leaf 11174042880))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 29 70 15597101520) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 23702515200 (.node 23434451040 (.node 11460556800 (.node 11427998400 (.leaf 11307067200) .empty) (.leaf 11639628000)) (.node 23611816800 (.leaf 23570246700) (.leaf 23637398400))) (.node 23861237400 (.node 23769345600 (.leaf 23744841120) (.leaf 23778097200)) (.node 23977633680 (.leaf 23963940000) (.leaf 24055231200))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 29 70 15597101520) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 11228817600 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 29 70 15597101520) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 10087677600 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 29 70 15597101520) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 24734209500 (.node 24381957600 (.node 24276938400 (.node 24210426240 (.leaf 24174612000) .empty) (.leaf 24297723450)) (.node 24549033600 (.leaf 24520816320) (.leaf 24676011360))) (.node 24942060000 (.node 24785560800 (.leaf 24775779600) (.leaf 24831206400)) (.node 25069968000 (.leaf 25025200200) (.leaf 25089864800))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 29 70 15597101520) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 25898172300 (.node 25477852400 (.node 25348523200 (.node 25274620800 (.leaf 25219194000) .empty) (.leaf 25461686250)) (.node 25762376640 (.leaf 25607181600) (.leaf 25865840000))) (.node 26106022800 (.node 26030440800 (.leaf 25995169200) (.leaf 26072766720)) (.node 26291865600 (.leaf 26189163000) (.leaf 26305559280))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 29 70 15597101520) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 25141596480 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 29 70 15597101520) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 27003936960 (.node 26625649050 (.node 26538351840 (.node 26502537600 (.leaf 26453700000) .empty) (.leaf 26604864000)) (.node 26848741920 (.leaf 26641815200) (.leaf 26937424800))) (.node 27159132000 (.node 27062135100 (.leaf 27039751200) (.leaf 27113486400)) (.node 27269985600 (.leaf 27236729520) (.leaf 27322495200))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 29 70 15597101520) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 27805778000 (.node 27469522080 (.node 27417790400 (.leaf 27397893600) (.leaf 27436266000)) (.node 27547119600 (.leaf 27511848000) (.leaf 27676448800))) (.node 28358366400 (.node 28193765600 (.leaf 27935107200) (.leaf 28323094800)) (.node 28433948400 (.leaf 28400692320) (.leaf 28517088600))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 29 70 15597101520) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 27353125800 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 29 70 15597101520) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 26383156800 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 29 70 15597101520) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 24125774400 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 29 70 15597101520) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 7914947040 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 29 70 15597101520) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 29228399200 (.node 28866277440 (.node 28756728000 (.node 28711082400 (.leaf 28633484880) .empty) (.leaf 28830463200)) (.node 29021472480 (.leaf 28932789600) (.leaf 29176667520))) (.node 29416514400 (.node 29331862560 (.leaf 29265350400) (.leaf 29367676800)) (.node 29564655120 (.leaf 29487057600) (.leaf 29597911200))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 29 70 15597101520) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 30392362000 (.node 29972042100 (.node 29839773600 (.node 29797447680 (.leaf 29764191600) .empty) (.leaf 29875045200)) (.node 30107837760 (.leaf 30004374400) (.leaf 30263032800))) (.node 30651020400 (.node 30521691200 (.leaf 30408528150) (.leaf 30595593600)) (.node 30728617920 (.leaf 30686292000) (.leaf 30780349600))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 29 70 15597101520) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 29681051400 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 29 70 15597101520) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 31260715200 (.node 31039008000 (.node 30928154400 (.node 30875644800 (.leaf 30845014200) .empty) (.leaf 30961410480)) (.node 31136004900 (.leaf 31084653600) (.leaf 31194203040))) (.node 31572490950 (.node 31488256800 (.leaf 31349398080) (.leaf 31556324800)) (.node 31695602400 (.leaf 31593276000) (.leaf 31744440000))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 29 70 15597101520) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 32435763360 (.node 32167699200 (.node 32008977000 (.node 31906274400 (.leaf 31892580720) .empty) (.leaf 32092117200)) (.node 32258397600 (.leaf 32232816000) (.leaf 32299967700))) (.node 32823750960 (.node 32727895200 (.leaf 32590958400) (.leaf 32736453750)) (.node 32923519200 (.leaf 32849616800) (.leaf 32978946000))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 29 70 15597101520) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 31814983200 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 29 70 15597101520) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 30800246400 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 29 70 15597101520) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 33649106400 (.node 33366933600 (.node 33172939800 (.node 33128172000 (.leaf 33108275200) .empty) (.leaf 33256080000)) (.node 33463930500 (.leaf 33422360400) (.leaf 33522128640))) (.node 33987713760 (.node 33900416550 (.leaf 33677323680) (.leaf 33921201600)) (.node 34072365600 (.leaf 34023528000) (.leaf 34142908800))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 29 70 15597101520) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 34608493920 (.node 34453298880 (.node 34420042800 (.node 34336902600 (.leaf 34234200000) .empty) (.leaf 34428794400)) (.node 34560741600 (.leaf 34495624800) (.leaf 34586323200))) (.node 35041406400 (.node 34763688960 (.leaf 34627893300) (.leaf 34918884000)) (.node 35064379350 (.leaf 35055820800) (.leaf 35112877800))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 29 70 15597101520) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 34220506320 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 29 70 15597101520) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 35553772800 (.node 35384469120 (.node 35268072840 (.node 35251444800 (.leaf 35177542400) .empty) (.leaf 35306871600)) (.node 35456097600 (.leaf 35436200800) (.leaf 35500865400))) (.node 35850054240 (.node 35750286000 (.leaf 35694859200) (.leaf 35791856100)) (.node 35977032000 (.leaf 35877441600) (.leaf 35993311200))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 29 70 15597101520) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 36664828200 (.node 36400291200 (.node 36276840600 (.leaf 36249127200) (.leaf 36315639360)) (.node 36548431920 (.leaf 36470834400) (.leaf 36581688000))) (.node 36823550400 (.node 36729492800 (.leaf 36699062400) (.leaf 36781224480)) (.node 36914248800 (.leaf 36888667200) (.leaf 36936419520))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 29 70 15597101520) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 36082846800 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 29 70 15597101520) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 35151676560 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 29 70 15597101520) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 33056543520 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 29 70 15597101520) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 37712394720 (.node 37479602160 (.node 37425880800 (.node 37246809600 (.leaf 37080529200) .empty) (.leaf 37440803400)) (.node 37579370400 (.leaf 37505468000) (.leaf 37634797200))) (.node 37881698400 (.node 37784023200 (.leaf 37764126400) (.leaf 37828791000)) (.node 37981944000 (.leaf 37893455600) (.leaf 38022784800))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 29 70 15597101520) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 38577052800 (.node 38281443200 (.node 38205367200 (.node 38177979840 (.leaf 38119781700) .empty) (.leaf 38244492000)) (.node 38321236800 (.leaf 38304957600) (.leaf 38410772400))) (.node 38728216800 (.node 38604766200 (.leaf 38594556000) (.leaf 38643564960)) (.node 38847258450 (.leaf 38798760000) (.leaf 38909613600))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 29 70 15597101520) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 38078211600 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 29 70 15597101520) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 39753806400 (.node 39264345120 (.node 39216592800 (.node 39109150080 (.leaf 39057418400) .empty) (.leaf 39242174400)) (.node 39408454800 (.leaf 39283744500) (.leaf 39574735200))) (.node 39848608800 (.node 39786364800 (.leaf 39768729000) (.leaf 39807527760)) (.node 39962722800 (.leaf 39907296000) (.leaf 40011221250))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 29 70 15597101520) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 40609368800 (.node 40447707300 (.node 40239856800 (.node 40209624000 (.leaf 40092052000) .empty) (.leaf 40350710400)) (.node 40505905440 (.leaf 40480039600) (.leaf 40572417600))) (.node 40738698000 (.node 40649162400 (.leaf 40632883200) (.leaf 40670229600)) (.node 40904978400 (.leaf 40868027200) (.leaf 40932691800))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 29 70 15597101520) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 40040320320 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 29 70 15597101520) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 39026988000 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 29 70 15597101520) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 41691031200 (.node 41437075680 (.node 41186376000 (.node 41175184050 (.leaf 41126685600) .empty) (.leaf 41237539200)) (.node 41611670100 (.leaf 41535093600) (.leaf 41644002400))) (.node 42081732000 (.node 41902660800 (.leaf 41736380400) (.leaf 42019057080)) (.node 42114290400 (.leaf 42096654600) (.leaf 42135453360))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 29 70 15597101520) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 42567782400 (.node 42368245920 (.node 42290648400 (.node 42235221600 (.leaf 42176534400) .empty) (.leaf 42339146850)) (.node 42523440960 (.leaf 42419977600) (.leaf 42537549600))) (.node 42807965200 (.node 42678636000 (.leaf 42618945600) (.leaf 42775632900)) (.node 42900343200 (.leaf 42833831040) (.leaf 42937294400))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 29 70 15597101520) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 42147705600 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 29 70 15597101520) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 43514301600 (.node 43260617400 (.node 43066623600 (.node 42998155200 (.leaf 42977088000) .empty) (.leaf 43195952800)) (.node 43454611200 (.leaf 43299416160) (.leaf 43503109650))) (.node 43819776000 (.node 43609806240 (.leaf 43565464800) (.leaf 43765001280)) (.node 44018956800 (.leaf 43939595700) (.leaf 44064306000))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 29 70 15597101520) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 44851366560 (.node 44463378960 (.node 44424580200 (.leaf 44409657600) (.leaf 44442216000)) (.node 44641396800 (.leaf 44563147200) (.leaf 44696171520))) (.node 45006561600 (.node 44895708000 (.leaf 44865475200) (.leaf 44946871200)) (.node 45265220000 (.leaf 45088243200) (.leaf 45394549200))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 29 70 15597101520) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 44230586400 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 29 70 15597101520) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 42960808800 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 29 70 15597101520) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 40971490560 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 29 70 15597101520) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 36955818900 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 29 70 15597101520) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 28600228800 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 29 70 15597101520) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (29 * maximumGapScale : ℕ) 21
      (70 * (maximumGapScale / 10) : ℕ) 42135453360 =
      [0, 232792560, 6285399120, 9078909840, 14898723840, 22115293200, 37712394720, 37712394720, 38177979840, 41902660800, 42601038480, 43299416160, 50748778080, 53076703680, 54240666480, 56103006960, 57034177200, 62621198640, 64250746560, 64483539120, 65181916800] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 29 70 42135453360 = 15597101520 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 29 70 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 29 70 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 29 70 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 29 70 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 29 70 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 29 70 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 29 70 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 29 70 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 29 70 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 29 70 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 29 70 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 29 70 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 29 70 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 29 70 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 29 70 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 29 70 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 29 70 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 29 70 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 29 70 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 29 70 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 29 70 20 phases = true := by
  decide +kernel

theorem exactSample_29_70 :
    ramseyMaxGap ((29 : ℕ) : ℝ) 21 (((70 : ℕ) : ℝ)/10) =
      ((15597101520 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 29 70 (by decide) 15597101520 42135453360 phases ?_ phasesBound witnessGap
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
