import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 646646000 (.node 268606800 (.node 166280400 (.leaf 0) (.leaf 232792560)) (.node 332560800 (.leaf 306306000) (.leaf 387987600))) (.node 1437836400 (.node 905304400 (.leaf 775975200) (.leaf 1163962800)) (.node 1551950400 (.leaf 1522105200) .empty)))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 44 65 21450171600) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 2327925600 (.node 1848646800 (.node 1711710000 (.leaf 1662804000) (.leaf 1745944200)) (.node 2161645200 (.leaf 2095133040) (.leaf 2250328080))) (.node 2845242400 (.node 2775603600 (.leaf 2660486400) (.leaf 2793510720)) (.node 3026303280 (.leaf 2909907000) .empty)))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 44 65 21450171600) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1574773200 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 44 65 21450171600) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 3879876000 (.node 3491888400 (.node 3181498320 (.leaf 3159327600) (.leaf 3259095840)) (.node 3658168800 (.leaf 3614410800) (.leaf 3724680960))) (.node 4190266080 (.node 4112668560 (.leaf 4029102000) (.leaf 4157010000)) (.node 4526522000 (.leaf 4267863600) .empty)))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 44 65 21450171600) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 10346336000 (.node 10010080080 (.node 9777287520 (.leaf 9401238000) (.leaf 9976824000)) (.node 10143104400 (.leaf 10087677600) .empty)) (.node 10941250320 (.node 10654736400 (.leaf 10475665200) (.leaf 10863652800)) (.node 11057646600 (.leaf 10974506400) .empty)))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 44 65 21450171600) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 4655851200 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 44 65 21450171600) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 3103900800 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 44 65 21450171600) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 12156944800 (.node 11872420560 (.node 11639628000 (.leaf 11140786800) (.leaf 11768957200)) (.node 11972188800 (.leaf 11908234800) (.leaf 12027615600))) (.node 12570798240 (.node 12415603200 (.leaf 12286274000) (.leaf 12544932400)) (.node 12958785840 (.leaf 12803590800) .empty)))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 44 65 21450171600) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 13762148400 (.node 13488274800 (.node 13161733200 (.leaf 13036383360) (.leaf 13191578400)) (.node 13625211600 (.leaf 13501968480) .empty)) (.node 13967553600 (.node 13889956080 (.leaf 13801273200) (.leaf 13899085200)) (.node 14396382000 (.leaf 14226212000) .empty)))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 44 65 21450171600) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 12969871200 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 44 65 21450171600) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 15364308960 (.node 14798955600 (.node 14549535000 (.leaf 14433138720) (.leaf 14743528800)) (.node 14965236000 (.leaf 14898723840) (.leaf 15131516400))) (.node 15713497800 (.node 15648833200 (.leaf 15519504000) (.leaf 15668730000)) (.node 15829894080 (.leaf 15796638000) .empty)))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 44 65 21450171600) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 16683466800 (.node 16295479200 (.node 16036820800 (.leaf 16026872400) (.leaf 16166150000)) (.node 16479262800 (.leaf 16424808400) .empty)) (.node 16922228400 (.node 16794320400 (.leaf 16761064320) (.leaf 16838661840)) (.node 17071454400 (.leaf 16993856880) .empty)))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 44 65 21450171600) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 15907491600 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 44 65 21450171600) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 14415231600 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 44 65 21450171600) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 11088277200 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 44 65 21450171600) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 18290844000 (.node 17769832080 (.node 17293161600 (.leaf 17280370800) (.leaf 17459442000)) (.node 17847429600 (.leaf 17792002800) (.leaf 17925027120))) (.node 18856197360 (.node 18623404800 (.leaf 18533869200) (.leaf 18789685200)) (.node 19288526400 (.leaf 19205386200) .empty)))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 44 65 21450171600) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 20046026000 (.node 19787367600 (.node 19528709200 (.leaf 19513494000) (.leaf 19650430800)) (.node 19924304400 (.leaf 19916696800) (.leaf 20020160160))) (.node 20369349000 (.node 20286208800 (.leaf 20175355200) (.leaf 20304684400)) (.node 20718537840 (.leaf 20563342800) .empty)))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 44 65 21450171600) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 19399380000 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 44 65 21450171600) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 22115293200 (.node 21649708080 (.node 21040866000 (.leaf 20951330400) (.leaf 21283891200)) (.node 21782732400 (.leaf 21727305600) (.leaf 21870248400))) (.node 22580878320 (.node 22294364400 (.leaf 22281573600) (.leaf 22503280800)) (.node 22780414800 (.leaf 22736073360) .empty)))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 44 65 21450171600) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 23547862800 (.node 23408585200 (.node 23149926800 (.leaf 22891268400) (.leaf 23279256000)) (.node 23537914400 (.leaf 23512048560) .empty)) (.node 23778097200 (.node 23667243600 (.leaf 23611816800) (.leaf 23744841120)) (.node 23906005200 (.leaf 23861237400) .empty)))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 44 65 21450171600) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 22813670880 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 44 65 21450171600) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 20785050000 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 44 65 21450171600) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 24801361200 (.node 24598413840 (.node 24210426240 (.leaf 24055231200) (.leaf 24443218800)) (.node 24676011360 (.leaf 24609499200) (.leaf 24775779600))) (.node 25178353200 (.node 25141596480 (.leaf 24831206400) (.leaf 25159503600)) (.node 25607181600 (.leaf 25538713200) .empty)))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 44 65 21450171600) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 26413002000 (.node 25949523600 (.node 25773462000 (.leaf 25684779120) (.leaf 25812586800)) (.node 26383156800 (.leaf 26072766720) .empty)) (.node 26771144400 (.node 26604864000 (.leaf 26538351840) (.leaf 26615949360)) (.node 27029802800 (.leaf 27003936960) .empty)))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 44 65 21450171600) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 25675650000 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 44 65 21450171600) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 27602546400 (.node 27417790400 (.node 27288461200 (.leaf 27261234000) (.leaf 27353125800)) (.node 27469522080 (.leaf 27436266000) (.leaf 27547119600))) (.node 27935107200 (.node 27702314640 (.leaf 27666500400) (.leaf 27805778000)) (.node 28517088600 (.leaf 28433948400) .empty)))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 44 65 21450171600) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 29487057600 (.node 29099070000 (.node 28711082400 (.leaf 28633484880) (.leaf 28919998800)) (.node 29431630800 (.leaf 29228399200) .empty)) (.node 30263032800 (.node 29597911200 (.leaf 29564655120) (.leaf 30173497200)) (.node 30495825360 (.leaf 30429313200) .empty)))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 44 65 21450171600) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 28600228800 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 44 65 21450171600) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 27159132000 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 44 65 21450171600) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 23925902000 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 44 65 21450171600) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 17226649440 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 44 65 21450171600) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 31563932400 (.node 31039008000 (.node 30909678800 (.leaf 30651020400) (.leaf 30928154400)) (.node 31297666400 (.leaf 31168337200) (.leaf 31426995600))) (.node 31814983200 (.node 31700869200 (.leaf 31685654000) (.leaf 31785138000)) (.node 31925836800 (.leaf 31837806000) .empty)))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 44 65 21450171600) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 32923519200 (.node 32513360880 (.node 32358165840 (.leaf 32008977000) (.leaf 32424678000)) (.node 32652219600 (.leaf 32590958400) (.leaf 32680494000))) (.node 33172939800 (.node 33056543520 (.leaf 33038636400) (.leaf 33108275200)) (.node 33366933600 (.leaf 33289336080) .empty)))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 44 65 21450171600) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 31974742800 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 44 65 21450171600) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 34375701360 (.node 33921201600 (.node 33522128640 (.leaf 33444531120) (.leaf 33754921200)) (.node 34142908800 (.leaf 33987713760) (.leaf 34292134800))) (.node 34789554800 (.node 34453298880 (.leaf 34420042800) (.leaf 34530896400)) (.node 35048213200 (.leaf 34918884000) .empty)))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 44 65 21450171600) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 35960324400 (.node 35694859200 (.node 35417725200 (.leaf 35384469120) (.leaf 35545633200)) (.node 35916566400 (.leaf 35850054240) .empty)) (.node 36415407600 (.node 36315639360 (.leaf 36082846800) (.leaf 36393236880)) (.node 36664828200 (.leaf 36470834400) .empty)))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 44 65 21450171600) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 35306871600 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 44 65 21450171600) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 33422360400 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 44 65 21450171600) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 37589151600 (.node 37246809600 (.node 36914248800 (.leaf 36799131600) (.leaf 36988151200)) (.node 37413090000 (.leaf 37324407120) (.leaf 37479602160))) (.node 37999962000 (.node 37726088400 (.leaf 37712394720) (.leaf 37863025200)) (.node 38043205200 (.leaf 38022784800) .empty)))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 44 65 21450171600) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 39186747600 (.node 38669430800 (.node 38255577360 (.leaf 38244492000) (.leaf 38410772400)) (.node 38928089200 (.leaf 38798760000) .empty)) (.node 39408454800 (.node 39306128400 (.leaf 39242174400) (.leaf 39341942640)) (.node 39664270800 (.leaf 39574735200) .empty)))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 44 65 21450171600) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 38052630000 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 44 65 21450171600) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 40738698000 (.node 40406137200 (.node 40273112880 (.leaf 40239856800) (.leaf 40350710400)) (.node 40559626800 (.leaf 40505905440) (.leaf 40609368800))) (.node 41237539200 (.node 41126685600 (.leaf 40917769200) (.leaf 41204283120)) (.node 41351310000 (.leaf 41320679400) .empty)))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 44 65 21450171600) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 42678636000 (.node 42235221600 (.node 42135453360 (.leaf 42068941200) (.leaf 42171267600)) (.node 42549306800 (.leaf 42290648400) .empty)) (.node 43232904000 (.node 43066623600 (.leaf 42807965200) (.leaf 43221818640)) (.node 43424766000 (.leaf 43299416160) .empty)))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 44 65 21450171600) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 41902660800 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 44 65 21450171600) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 40156716600 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 44 65 21450171600) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 36781224480 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 44 65 21450171600) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 44064306000 (.node 43765001280 (.node 43614370800 (.leaf 43454611200) (.leaf 43751307600)) (.node 43997793840 (.leaf 43888244400) (.leaf 44025181200))) (.node 44678264400 (.node 44230586400 (.leaf 44152988880) (.leaf 44489244800)) (.node 44812567800 (.leaf 44696171520) .empty)))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 44 65 21450171600) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 45911866000 (.node 45394549200 (.node 45084159120 (.leaf 45061988400) (.leaf 45161756640)) (.node 45627341760 (.leaf 45560829600) (.leaf 45782536800))) (.node 46092926880 (.node 45976530600 (.leaf 45931762800) (.leaf 46059670800)) (.node 46299853600 (.leaf 46170524400) .empty)))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 44 65 21450171600) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 45006561600 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 44 65 21450171600) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 47185261200 (.node 46946499600 (.node 46687841200 (.leaf 46558512000) (.leaf 46742295600)) (.node 47057353200 (.leaf 47024097120) (.leaf 47101694640))) (.node 47543403600 (.node 47334487200 (.leaf 47256889680) (.leaf 47489682240)) (.node 47722474800 (.leaf 47556194400) .empty)))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 44 65 21450171600) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 48553876800 (.node 48188059920 (.node 48055035600 (.leaf 48032864880) (.leaf 48110462400)) (.node 48438759600 (.leaf 48369120800) .empty)) (.node 49052718000 (.node 48825176400 (.leaf 48796902000) (.leaf 48886437600)) (.node 49468419000 (.leaf 49119230160) .empty)))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 44 65 21450171600) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 47955267360 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 44 65 21450171600) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 46429182800 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 44 65 21450171600) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 50309058800 (.node 49791742000 (.node 49662412800 (.leaf 49639590000) (.leaf 49776526800)) (.node 50050400400 (.leaf 49913463600) (.leaf 50179729600))) (.node 50748778080 (.node 50549241600 (.leaf 50438388000) (.leaf 50567717200)) (.node 50981570640 (.leaf 50826375600) .empty)))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 44 65 21450171600) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 52133281200 (.node 51912740880 (.node 51303898800 (.leaf 51214363200) (.leaf 51546924000)) (.node 52045765200 (.leaf 51990338400) .empty)) (.node 52843911120 (.node 52557397200 (.leaf 52378326000) (.leaf 52766313600)) (.node 52960307400 (.leaf 52877167200) .empty)))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 44 65 21450171600) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 51048082800 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 44 65 21450171600) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 54007873920 (.node 53775081360 (.node 53542288800 (.leaf 53043447600) (.leaf 53671618000)) (.node 53874849600 (.leaf 53810895600) (.leaf 53930276400))) (.node 54188934800 (.node 54059605600 (.leaf 54041130000) (.leaf 54124270200)) (.node 54318264000 (.leaf 54216162000) .empty)))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 44 65 21450171600) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 55064394000 (.node 54872532000 (.node 54706251600 (.leaf 54473459040) (.leaf 54861446640)) (.node 55038812400 (.leaf 54939044160) .empty)) (.node 55664809200 (.node 55404629280 (.leaf 55094239200) (.leaf 55422536400)) (.node 55870214400 (.leaf 55801746000) .empty)))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 44 65 21450171600) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 54447593200 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 44 65 21450171600) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 52999106160 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 44 65 21450171600) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 49551559200 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 44 65 21450171600) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 43434190800 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 44 65 21450171600) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 30569338800 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 44 65 21450171600) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (44 * maximumGapScale : ℕ) 21
      (65 * (maximumGapScale / 10) : ℕ) 18290844000 =
      [0, 5320972800, 8480300400, 11972188800, 13801273200, 16461759600, 27768826800, 28433948400, 33256080000, 34586323200, 42401502000, 43731745200, 45228268800, 52378326000, 55870214400, 59860944000, 62521430400, 69006366000, 72997095600, 94447267200, 94447267200] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 44 65 18290844000 = 21450171600 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 44 65 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 44 65 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 44 65 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 44 65 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 44 65 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 44 65 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 44 65 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 44 65 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 44 65 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 44 65 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 44 65 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 44 65 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 44 65 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 44 65 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 44 65 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 44 65 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 44 65 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 44 65 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 44 65 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 44 65 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 44 65 20 phases = true := by
  decide +kernel

theorem exactSample_44_65 :
    ramseyMaxGap ((44 : ℕ) : ℝ) 21 (((65 : ℕ) : ℝ)/10) =
      ((21450171600 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 44 65 (by decide) 21450171600 18290844000 phases ?_ phasesBound witnessGap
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
