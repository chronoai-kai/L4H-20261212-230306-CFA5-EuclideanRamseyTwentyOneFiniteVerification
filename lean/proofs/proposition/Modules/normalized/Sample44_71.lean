import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 569048480 (.node 284524240 (.node 155195040 (.leaf 77597520) (.leaf 232792560)) (.node 310390080 (.leaf 299304720) (.leaf 465585120))) (.node 1128148560 (.node 831402000 (.leaf 698377680) (.leaf 853572720)) (.node 1241560320 (.leaf 1163962800) (.leaf 1280359080))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 44 71 22348085760) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 2204682480 (.node 1862340480 (.node 1396755360 (.leaf 1370889520) (.leaf 1629547920)) (.node 1939938000 (.leaf 1928852640) (.leaf 2194901280))) (.node 2457254800 (.node 2327925600 (.leaf 2250328080) (.leaf 2369006640)) (.node 2560718160 (.leaf 2460949920) (.leaf 2668160880))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 44 71 22348085760) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1363499280 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 44 71 22348085760) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 3414290880 (.node 3259095840 (.node 2847232080 (.leaf 2793510720) (.leaf 3026303280)) (.node 3336693360 (.leaf 3320357040) (.leaf 3375492120))) (.node 4030986960 (.node 3543620080 (.leaf 3491888400) (.leaf 3558400560)) (.node 4090497840 (.leaf 4086802720) (.leaf 4190266080))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 44 71 22348085760) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 4888643760 (.node 4500656160 (.node 4387244400 (.leaf 4345461120) (.leaf 4423058640)) (.node 4629985360 (.leaf 4622595120) (.leaf 4733448720))) (.node 5431826400 (.node 5173168000 (.leaf 5121436320) (.leaf 5299454160)) (.node 5587021440 (.leaf 5463778320) (.leaf 5716350640))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 44 71 22348085760) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 4208173200 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 44 71 22348085760) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 2726998560 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 44 71 22348085760) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 6518191680 (.node 5986094400 (.node 5819814000 (.leaf 5748185520) (.leaf 5927256720)) (.node 6252143040 (.leaf 6052606560) (.leaf 6259533280))) (.node 6802715920 (.node 6673386720 (.leaf 6634587960) (.leaf 6750984240)) (.node 7216569360 (.leaf 6906179280) (.leaf 7349593680))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 44 71 22348085760) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 8380532160 (.node 7881690960 (.node 7604556960 (.leaf 7467269040) (.leaf 7682154480)) (.node 7992544560 (.leaf 7889081200) (.leaf 8229901680))) (.node 8690922240 (.node 8413788240 (.leaf 8394225840) (.leaf 8613324720)) (.node 8729721000 (.leaf 8711342640) (.leaf 8846117280))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 44 71 22348085760) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 7449361920 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 44 71 22348085760) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 10043336160 (.node 9421972560 (.node 9078909840 (.leaf 9007281360) (.leaf 9245190240)) (.node 9777287520 (.leaf 9511238880) (.leaf 10010080080))) (.node 10547293680 (.node 10165275120 (.leaf 10061811760) (.leaf 10475665200)) (.node 10608689520 (.leaf 10579128560) (.leaf 10708457760))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 44 71 22348085760) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 11562030480 (.node 11140786800 (.node 10863652800 (.leaf 10824854040) (.leaf 10941250320)) (.node 11324673360 (.leaf 11148177040) (.leaf 11488997520))) (.node 11950018080 (.node 11672884080 (.leaf 11665493840) (.leaf 11872420560)) (.node 12105213120 (.leaf 12087306000) (.leaf 12204981360))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 44 71 22348085760) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 10726364880 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 44 71 22348085760) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 8975446480 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 44 71 22348085760) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 5720045760 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 44 71 22348085760) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 13568480640 (.node 12751859120 (.node 12570798240 (.leaf 12338005680) (.leaf 12648395760)) (.node 13036383360 (.leaf 12803590800) (.leaf 13302432000))) (.node 13838224400 (.node 13734761040 (.leaf 13627318320) (.leaf 13806389520)) (.node 14083949880 (.leaf 13967553600) (.leaf 14102328240))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 44 71 22348085760) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 14924589680 (.node 14419445040 (.node 14255120880 (.leaf 14200346160) (.leaf 14399882640)) (.node 14812958160 (.leaf 14433138720) (.leaf 14821126320))) (.node 15209113920 (.node 15053918880 (.leaf 14931979920) (.leaf 15131516400)) (.node 15364308960 (.leaf 15346401840) (.leaf 15464077200))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 44 71 22348085760) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 14122748640 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 44 71 22348085760) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 16295479200 (.node 16010954960 (.node 15907491600 (.leaf 15597101520) (.leaf 15996174480)) (.node 16140284160 (.leaf 16062686640) (.leaf 16179082920))) (.node 16827576480 (.node 16561527840 (.leaf 16554137600) (.leaf 16761064320)) (.node 16993856880 (.leaf 16886414160) (.leaf 17093625120))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 44 71 22348085760) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 17925027120 (.node 17381844480 (.node 17349892560 (.leaf 17226649440) (.leaf 17359673760)) (.node 17640502880 (.leaf 17514216720) (.leaf 17692234560))) (.node 18313014720 (.node 18183685520 (.leaf 18157819680) (.leaf 18191075760)) (.node 18426426480 (.leaf 18390612240) (.leaf 18468209760))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 44 71 22348085760) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 17097320240 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 44 71 22348085760) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 15467772320 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 44 71 22348085760) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 19399380000 (.node 19088989920 (.node 18701002320 (.leaf 18623404800) (.leaf 18723173040)) (.node 19270050800 (.leaf 19255270320) (.leaf 19321782480))) (.node 19554575040 (.node 19476977520 (.leaf 19438178760) (.leaf 19493313840)) (.node 19966438800 (.leaf 19787367600) (.leaf 20020160160))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 44 71 22348085760) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 20485745280 (.node 20330550240 (.node 20252952720 (.leaf 20203943760) (.leaf 20280340080)) (.node 20356416080 (.leaf 20352720960) (.leaf 20444664240))) (.node 20884818240 (.node 20618769600 (.leaf 20563342800) (.leaf 20873732880)) (.node 21158257120 (.leaf 20951330400) (.leaf 21184122960))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 44 71 22348085760) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 20145510000 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 44 71 22348085760) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 21982268880 (.node 21572110560 (.node 21506451120 (.leaf 21442781360) (.leaf 21533311800)) (.node 21685522320 (.leaf 21649708080) (.leaf 21960098160))) (.node 22503280800 (.node 22244622400 (.leaf 22115293200) (.leaf 22348085760)) (.node 22529146640 (.leaf 22514366160) (.leaf 22580878320))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 44 71 22348085760) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 23512048560 (.node 23225534640 (.node 22813670880 (.leaf 22736073360) (.leaf 23046463440)) (.node 23330987680 (.leaf 23279256000) (.leaf 23375111760))) (.node 23744841120 (.node 23589646080 (.leaf 23539435920) (.leaf 23628444840)) (.node 23877865440 (.leaf 23822438640) (.leaf 24132828720))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 44 71 22348085760) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 22658475840 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 44 71 22348085760) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 21416915520 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 44 71 22348085760) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 18605497680 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 44 71 22348085760) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 12266377200 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 44 71 22348085760) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 25241364720 (.node 24765546960 (.node 24443218800 (.leaf 24409962720) (.leaf 24676011360)) (.node 24908803920 (.leaf 24884299440) (.leaf 25219194000))) (.node 25762376640 (.node 25594929360 (.leaf 25374389040) (.leaf 25607181600)) (.node 25839974160 (.leaf 25773462000) (.leaf 26305559280))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 44 71 22348085760) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 27236729520 (.node 26837656560 (.node 26538351840 (.leaf 26484630480) (.leaf 26771144400)) (.node 26887540680 (.leaf 26848741920) (.leaf 27003936960))) (.node 27845571600 (.node 27669058560 (.leaf 27391924560) (.leaf 27702314640)) (.node 56103006960 (.leaf 27935107200) (.leaf 56282078160))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 44 71 22348085760) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 26469883440 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 44 71 22348085760) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 56878982160 (.node 56595979440 (.node 56431655280 (.leaf 56387531200) (.leaf 56568592080)) (.node 56672055440 (.leaf 56646189600) (.leaf 56801384640))) (.node 57230213040 (.node 57189372240 (.leaf 56934408960) (.leaf 57200457600)) (.node 57466506240 (.leaf 57266969760) (.leaf 57473896480))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 44 71 22348085760) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 58275737520 (.node 57887749920 (.node 57822090480 (.leaf 57732554880) (.leaf 57848951160)) (.node 57965347440 (.leaf 57940842960) (.leaf 58001161680))) (.node 58818920160 (.node 58430932560 (.leaf 58297908240) (.leaf 58663725120)) (.node 58896517680 (.leaf 58830005520) (.leaf 59362102800))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 44 71 22348085760) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 57499762320 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 44 71 22348085760) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 56335799520 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 44 71 22348085760) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 60060480480 (.node 59827687920 (.node 59594895360 (.leaf 59541174000) (.leaf 59690751120)) (.node 59905285440 (.leaf 59894200080) (.leaf 59944084200))) (.node 60725602080 (.node 60448468080 (.leaf 60293273040) (.leaf 60459553440)) (.node 60902115120 (.leaf 60758858160) (.leaf 60991650720))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 44 71 22348085760) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 62089101360 (.node 61690028400 (.node 61257699360 (.leaf 61224443280) (.leaf 61534833360)) (.node 62039217240 (.leaf 61922820960) (.leaf 62078016000))) (.node 63086783760 (.node 62456874480 (.leaf 62155613520) (.leaf 62621198640)) (.node 63164381280 (.leaf 63153295920) (.leaf 63319576320))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 44 71 22348085760) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 61081186320 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 44 71 22348085760) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 64516795200 (.node 64017954000 (.node 63707563920 (.leaf 63552368880) (.leaf 63785161440)) (.node 64250746560 (.leaf 64161210960) (.leaf 64483539120))) (.node 65298313080 (.node 64793929200 (.leaf 64782843840) (.leaf 65181916800)) (.node 65551646160 (.leaf 65337111840) (.leaf 65647501920))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 44 71 22348085760) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 66578672160 (.node 66268282080 (.node 65880294480 (.leaf 65715970320) (.leaf 66190684560)) (.node 66412391760 (.leaf 66345879600) (.leaf 66423477120))) (.node 66966659760 (.node 66811464720 (.leaf 66682135520) (.leaf 66944489040)) (.node 67277049840 (.leaf 67241235600) (.leaf 67354647360))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 44 71 22348085760) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 65701223280 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 44 71 22348085760) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 63331828560 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 44 71 22348085760) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 59526426960 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 44 71 22348085760) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 68012184240 (.node 67742634960 (.node 67483976560 (.leaf 67420306800) (.leaf 67509842400)) (.node 67775891040 (.leaf 67768500800) (.leaf 67975427520))) (.node 68363415120 (.node 68053025040 (.leaf 68041939680) (.leaf 68307988320)) (.node 68482093680 (.leaf 68441012640) (.leaf 68570341840))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 44 71 22348085760) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 68960319120 (.node 68722814160 (.node 68646417840 (.leaf 68596207680) (.leaf 68673805200)) (.node 68854866080 (.leaf 68781247920) (.leaf 68906597760))) (.node 69527377920 (.node 69372182880 (.leaf 69139390320) (.leaf 69449780400)) (.node 69656707120 (.leaf 69604975440) (.leaf 69671487600))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 44 71 22348085760) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 68574036960 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 44 71 22348085760) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 70613743200 (.node 70225755600 (.node 70070560560 (.leaf 69837768000) (.leaf 70203584880)) (.node 70500331440 (.leaf 70303353120) (.leaf 70536145680))) (.node 70768938240 (.node 70735682160 (.leaf 70652541960) (.leaf 70743072400)) (.node 71234523360 (.leaf 71001730800) (.leaf 71312120880))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 44 71 22348085760) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 71932901040 (.node 71700108480 (.node 71576865360 (.leaf 71567084160) (.leaf 71622510960)) (.node 71829437680 (.leaf 71741189520) (.leaf 71833132800))) (.node 72372620320 (.node 72099181440 (.leaf 72040343760) (.leaf 72165693600)) (.node 72631278720 (.leaf 72398486160) (.leaf 72747675000))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 44 71 22348085760) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 71544913440 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 44 71 22348085760) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 69682572960 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 44 71 22348085760) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 73562448960 (.node 73019266320 (.node 72915802960 (.leaf 72864071280) (.leaf 72930583440)) (.node 73458985600 (.leaf 73403169840) (.leaf 73462680720))) (.node 73795241520 (.node 73717644000 (.leaf 73580356080) (.leaf 73759427280)) (.node 73994778000 (.leaf 73872839040) (.leaf 74002168240))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 44 71 22348085760) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 74804009280 (.node 74507312880 (.node 74113799760 (.leaf 74105631600) (.leaf 74493619200)) (.node 74545350880 (.leaf 74526875280) (.leaf 74671637040))) (.node 75092228640 (.node 74959204320 (.leaf 74842808040) (.leaf 75088533520)) (.node 75191996880 (.leaf 75120368400) (.leaf 75299439600))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 44 71 22348085760) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 74028034080 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 44 71 22348085760) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 76721776560 (.node 76174898800 (.node 75890374560 (.leaf 75624325920) (.leaf 76123167120)) (.node 76588752240 (.leaf 76278362160) (.leaf 76660380720))) (.node 77054337360 (.node 76839451920 (.leaf 76821544800) (.leaf 76976739840)) (.node 77261264080 (.leaf 77253873840) (.leaf 77364727440))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 44 71 22348085760) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 78347629360 (.node 77985507600 (.node 77766408720 (.leaf 77752715040) (.leaf 77785971120)) (.node 78101903880 (.leaf 78063105120) (.leaf 78218300160))) (.node 78864946160 (.node 78451092720 (.leaf 78379464240) (.leaf 78794155440)) (.node 78916677840 (.leaf 78883421760) (.leaf 79149470400))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 44 71 22348085760) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 77602084560 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 44 71 22348085760) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 75358277280 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 44 71 22348085760) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 72786473760 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 44 71 22348085760) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 67393446120 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 44 71 22348085760) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 24143914080 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 44 71 22348085760) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (44 * maximumGapScale : ℕ) 21
      (71 * (maximumGapScale / 10) : ℕ) 26538351840 =
      [0, 5587021440, 27935107200, 27935107200, 28633484880, 37014017040, 39109150080, 55870214400, 59362102800, 61224443280, 61457235840, 64017954000, 65181916800, 67044257280, 68673805200, 76355959680, 78916677840, 82641358800, 84503699280, 85667662080, 98471252880] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 44 71 26538351840 = 22348085760 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 44 71 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 44 71 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 44 71 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 44 71 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 44 71 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 44 71 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 44 71 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 44 71 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 44 71 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 44 71 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 44 71 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 44 71 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 44 71 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 44 71 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 44 71 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 44 71 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 44 71 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 44 71 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 44 71 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 44 71 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 44 71 20 phases = true := by
  decide +kernel

theorem exactSample_44_71 :
    ramseyMaxGap ((44 : ℕ) : ℝ) 21 (((71 : ℕ) : ℝ)/10) =
      ((22348085760 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 44 71 (by decide) 22348085760 26538351840 phases ?_ phasesBound witnessGap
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
