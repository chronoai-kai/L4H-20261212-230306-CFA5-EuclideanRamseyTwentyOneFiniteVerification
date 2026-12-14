import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 581981400 (.node 387987600 (.node 232792560 (.node 206926720 (.leaf 126977760) .empty) (.leaf 318558240)) (.node 569048480 (.leaf 465585120) (.leaf 575134560))) (.node 1222160940 (.node 1181869920 (.leaf 902071170) (.leaf 1185125760)) (.node 1396755360 (.leaf 1241560320) (.leaf 1719083520))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 49 4 24443218800) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 2764411650 (.node 2327925600 (.node 2095133040 (.leaf 2069267200) (.leaf 2250328080)) (.node 2437475040 (.leaf 2431388960) (.leaf 2444321880))) (.node 3259095840 (.node 3047466240 (.leaf 3044210400) (.leaf 3084501420)) (.node 3581424000 (.leaf 3569485920) (.leaf 3724680960))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 49 4 24443218800) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1862340480 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 49 4 24443218800) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 4459815360 (.node 4190266080 (.node 4105614240 (.leaf 3957473520) (.leaf 4112668560)) (.node 4299815520 (.leaf 4293729440) (.leaf 4306662360))) (.node 4909806720 (.node 4862777920 (.leaf 4626752130) (.leaf 4906550880)) (.node 5121436320 (.leaf 4946841900) (.leaf 5422697280))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 49 4 24443218800) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 6169002840 (.node 5819814000 (.node 5587021440 (.leaf 5443764480) (.leaf 5793948160)) (.node 5975009040 (.leaf 5967954720) (.leaf 6052606560))) (.node 6489092610 (.node 6322155840 (.leaf 6285399120) (.leaf 6362996640)) (.node 6768891360 (.leaf 6725118400) (.leaf 6772147200))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 49 4 24443218800) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 5431826400 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 49 4 24443218800) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 3931607680 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 49 4 24443218800) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 7837349520 (.node 7449361920 (.node 7285037760 (.node 7138971840 (.leaf 6983776800) .empty) (.leaf 7294166880)) (.node 7682154480 (.leaf 7656288640) (.leaf 7830295200))) (.node 8225337120 (.node 8031343320 (.leaf 7914947040) (.leaf 8147739600)) (.node 8587458880 (.leaf 8380532160) (.leaf 8631231840))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 49 4 24443218800) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 9692635680 (.node 9156507360 (.node 9001312320 (.leaf 8846117280) (.leaf 9147378240)) (.node 9518629120 (.leaf 9311702400) (.leaf 9544494960))) (.node 9956358720 (.node 9777287520 (.leaf 9699690000) (.leaf 9893683800)) (.node 10087677600 (.leaf 10010080080) (.leaf 10242872640))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 49 4 24443218800) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 8634487680 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 49 4 24443218800) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 11199908720 (.node 10863652800 (.node 10496828160 (.leaf 10493572320) (.leaf 10708457760)) (.node 11018847840 (.leaf 11009718720) (.leaf 11174042880))) (.node 11562030480 (.node 11406835440 (.leaf 11380969600) (.leaf 11554976160)) (.node 11756024280 (.leaf 11639628000) (.leaf 11818699200))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 49 4 24443218800) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 12881188320 (.node 12325753440 (.node 12105213120 (.leaf 11950018080) (.leaf 12132600480)) (.node 12570798240 (.leaf 12355912800) (.leaf 12725993280))) (.node 13243310080 (.node 13036383360 (.leaf 12978185220) (.leaf 13062249200)) (.node 13417316640 (.leaf 13298274990) (.leaf 13424370960))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 49 4 24443218800) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 11872420560 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 49 4 24443218800) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 10463412960 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 49 4 24443218800) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 6809182380 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 49 4 24443218800) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 14475464640 (.node 13967553600 (.node 13734761040 (.node 13681039680 (.leaf 13618364760) .empty) (.leaf 13812358560)) (.node 14218253280 (.leaf 13994940960) (.leaf 14433138720))) (.node 14898723840 (.node 14743528800 (.leaf 14588333760) (.leaf 14840525700)) (.node 15105650560 (.leaf 14924589680) (.leaf 15160615470))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 49 4 24443218800) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 16337805120 (.node 15674699040 (.node 15543380160 (.leaf 15480705240) (.leaf 15597101520)) (.node 15857281440 (.leaf 15829894080) (.leaf 16295479200))) (.node 16605869280 (.node 16467010560 (.leaf 16450674240) (.leaf 16528271760)) (.node 16761064320 (.leaf 16702866180) (.leaf 16967991040))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 49 4 24443218800) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 15279657120 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 49 4 24443218800) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 18157819680 (.node 17459442000 (.node 17343045720 (.leaf 17141997600) (.leaf 17405720640)) (.node 17692234560 (.leaf 17537039520) (.leaf 17719621920))) (.node 18468209760 (.node 18329351040 (.leaf 18200145600) (.leaf 18390612240)) (.node 18623404800 (.leaf 18565206660) (.leaf 18730847520))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 49 4 24443218800) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 20020160160 (.node 19268061120 (.node 19004338080 (.leaf 18885296430) (.leaf 19205386200)) (.node 19399380000 (.leaf 19321782480) (.leaf 19554575040))) (.node 20427547140 (.node 20252952720 (.leaf 20062486080) (.leaf 20330550240)) (.node 20593188000 (.leaf 20485745280) (.leaf 20704844160))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 49 4 24443218800) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 18842503680 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 49 4 24443218800) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 17022955950 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 49 4 24443218800) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 21455714280 (.node 21184122960 (.node 21067726680 (.leaf 20866678560) (.leaf 21130401600)) (.node 21300519240 (.leaf 21261720480) (.leaf 21416915520))) (.node 21924826560 (.node 21830768960 (.leaf 21649708080) (.leaf 21882500640)) (.node 22192890720 (.leaf 22115293200) (.leaf 22289887620))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 49 4 24443218800) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 23279256000 (.node 22930067160 (.node 22470608160 (.leaf 22455528480) (.leaf 22567184640)) (.node 23046463440 (.leaf 22992742080) (.leaf 23124060960))) (.node 23744841120 (.node 23512048560 (.leaf 23318054760) (.leaf 23693109440)) (.node 23874170320 (.leaf 23787167040) (.leaf 23977633680))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 49 4 24443218800) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 22348085760 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 49 4 24443218800) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 24845315040 (.node 24332948640 (.node 24210426240 (.leaf 24152228100) (.leaf 24317868960)) (.node 24676011360 (.leaf 24429525120) (.leaf 24792407640))) (.node 25180395240 (.node 24986401440 (.leaf 24908803920) (.leaf 25141596480)) (.node 25552406880 (.leaf 25374389040) (.leaf 25555449920))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 49 4 24443218800) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 26538351840 (.node 25917571680 (.node 25736510800 (.leaf 25649507520) (.leaf 25839974160)) (.node 26072766720 (.leaf 26014568580) (.leaf 26180209440))) (.node 27042735720 (.node 26848741920 (.leaf 26707655520) (.leaf 27003936960)) (.node 27414747360 (.leaf 27236729520) (.leaf 27417790400))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 49 4 24443218800) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 25607181600 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 49 4 24443218800) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 24055231200 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 49 4 24443218800) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 20747636910 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 49 4 24443218800) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 13501968480 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 49 4 24443218800) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 28042549920 (.node 27702314640 (.node 27556819290 (.node 27511848000 (.leaf 27505336320) .empty) (.leaf 27598851280)) (.node 27876909060 (.leaf 27779912160) (.leaf 27935107200))) (.node 28711082400 (.node 28474205760 (.leaf 28400692320) (.leaf 28569996000)) (.node 28905076200 (.leaf 28866277440) (.leaf 29099070000))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 49 4 24443218800) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 29797447680 (.node 29374188480 (.node 29331862560 (.leaf 29280130880) (.leaf 29367676800)) (.node 29642252640 (.leaf 29419159770) (.leaf 29739249540))) (.node 30263032800 (.node 29952642720 (.leaf 29904890400) (.leaf 30211301120)) (.node 30432336480 (.leaf 30336546240) (.leaf 30573422880))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 49 4 24443218800) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 29277087840 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 49 4 24443218800) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 31281500250 (.node 31142471360 (.node 30961410480 (.leaf 30767416680) (.leaf 31139428320)) (.node 31230017280 (.leaf 31194203040) (.leaf 31236528960))) (.node 31767230880 (.node 31601590020 (.leaf 31504593120) (.leaf 31659788160)) (.node 32073641600 (.leaf 31814983200) (.leaf 32125373280))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 49 4 24443218800) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 33056543520 (.node 32629757160 (.node 32435763360 (.leaf 32294676960) (.leaf 32590958400)) (.node 32823750960 (.leaf 32707354680) (.leaf 33004811840))) (.node 33463930500 (.node 33143840730 (.leaf 33092357760) (.leaf 33366933600)) (.node 33677323680 (.leaf 33522128640) (.leaf 33935982080))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 49 4 24443218800) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 32262310080 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 49 4 24443218800) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 30728617920 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 49 4 24443218800) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 34918884000 (.node 34492097640 (.node 34453298880 (.node 34157017440 (.leaf 34124650560) .empty) (.leaf 34477803360)) (.node 34686091440 (.leaf 34505030560) (.leaf 34867152320))) (.node 35229274080 (.node 35006181210 (.leaf 34954698240) (.leaf 35215165440)) (.node 35384469120 (.leaf 35326270980) (.leaf 35539664160))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 49 4 24443218800) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 36548431920 (.node 36315639360 (.node 36019357920 (.leaf 35986991040) (.leaf 36279825120)) (.node 36354438120 (.leaf 36340143840) (.leaf 36367371040))) (.node 37077505920 (.node 36781224480 (.leaf 36729492800) (.leaf 36817038720)) (.node 37402004640 (.leaf 37246809600) (.leaf 37557199680))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 49 4 24443218800) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 35850054240 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 49 4 24443218800) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 77287129920 (.node 38177979840 (.node 37881698400 (.leaf 37849331520) (.leaf 38142165600)) (.node 38410772400 (.leaf 38229711520) (.leaf 76964801760))) (.node 77752715040 (.node 77461724340 (.leaf 77442324960) (.leaf 77498759520)) (.node 78101903880 (.leaf 77781814110) (.leaf 78108750720))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 49 4 24443218800) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 78556907520 (.node 78365327040 (.node 78295897680 (.leaf 78218300160) (.leaf 78334696440)) (.node 78476958560 (.leaf 78451092720) (.leaf 78489891480))) (.node 79231632480 (.node 78827142240 (.leaf 78683885280) (.leaf 79149470400)) (.node 79324064820 (.leaf 79304665440) (.leaf 79361100000))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 49 4 24443218800) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 78114836800 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 49 4 24443218800) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 37712394720 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 49 4 24443218800) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 33987713760 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 49 4 24443218800) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 80419248000 (.node 80158238160 (.node 80080640640 (.node 79977177280 (.leaf 79964244360) .empty) (.leaf 80152269120)) (.node 80339299040 (.leaf 80313433200) (.leaf 80352231960))) (.node 81011810880 (.node 80689482720 (.leaf 80546225760) (.leaf 80908347520)) (.node 81167005920 (.leaf 81093972960) (.leaf 81186405300))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 49 4 24443218800) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 82175773680 (.node 81839517760 (.node 81710188560 (.leaf 81477396000) (.leaf 81826584840)) (.node 82014609600 (.leaf 81942981120) (.leaf 82020578640))) (.node 82506584160 (.node 82281588480 (.leaf 82214572440) (.leaf 82408566240)) (.node 82770688000 (.leaf 82551823200) (.leaf 82874151360))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 49 4 24443218800) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 81223440480 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 49 4 24443218800) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 83805321600 (.node 83184541440 (.node 83048745780 (.leaf 83029346400) (.leaf 83085780960)) (.node 83572529040 (.leaf 83339736480) (.leaf 83701858240))) (.node 84076912920 (.node 83882919120 (.leaf 83876950080) (.leaf 84038114160)) (.node 84270906720 (.leaf 84143928960) (.leaf 84368924640))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 49 4 24443218800) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 85202076960 (.node 84818653920 (.node 84633028480 (.leaf 84590996490) (.leaf 84736491840)) (.node 84911086260 (.leaf 84891686880) (.leaf 85046881920))) (.node 85739290560 (.node 85564198720 (.leaf 85434869520) (.leaf 85667662080)) (.node 85900454640 (.leaf 85745259600) (.leaf 85939253400))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 49 4 24443218800) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 84414163680 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 49 4 24443218800) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 82956313440 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 49 4 24443218800) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 87245478320 (.node 86598832320 (.node 86133247200 (.leaf 86006269440) (.leaf 86453336970)) (.node 86909222400 (.leaf 86773426740) (.leaf 87064417440))) (.node 87601631040 (.node 87426539200 (.leaf 87297210000) (.leaf 87530002560)) (.node 87762795120 (.leaf 87607600080) (.leaf 87801593880))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 49 4 24443218800) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 89107818800 (.node 88510181760 (.node 87995587680 (.leaf 87868609920) (.leaf 88315677450)) (.node 88771562880 (.leaf 88635767220) (.leaf 88926757920))) (.node 89463971520 (.node 89288879680 (.leaf 89159550480) (.leaf 89392343040)) (.node 89625135600 (.leaf 89469940560) (.leaf 89663934360))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 49 4 24443218800) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 87803876160 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 49 4 24443218800) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 90789098400 (.node 90178017930 (.node 89741531880 (.leaf 89730950400) (.leaf 89857928160)) (.node 90498107700 (.leaf 90372522240) (.leaf 90633903360))) (.node 91254683520 (.node 91021890960 (.leaf 90970159280) (.leaf 91151220160)) (.node 91487476080 (.leaf 91326312000) (.leaf 91526274840))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 49 4 24443218800) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 93013560640 (.node 92360448180 (.node 91720268640 (.leaf 91593290880) (.leaf 92040358410)) (.node 92651438880 (.leaf 92496243840) (.leaf 92884231440))) (.node 93455631360 (.node 93349816560 (.leaf 93188652480) (.leaf 93388615320)) (.node 94513779360 (.leaf 93582609120) (.leaf 95444949600))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 49 4 24443218800) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 91528557120 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 49 4 24443218800) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 89666216640 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 49 4 24443218800) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 85941535680 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 49 4 24443218800) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 79615055520 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 49 4 24443218800) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 27469522080 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 49 4 24443218800) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (49 * maximumGapScale : ℕ) 21
      (4 * (maximumGapScale / 10) : ℕ) 38410772400 =
      [0, 0, 12803590800, 12803590800, 27702314640, 27702314640, 33522128640, 33522128640, 35151676560, 35151676560, 59594895360, 59594895360, 74726411760, 74726411760, 78218300160, 78218300160, 89392343040, 89392343040, 93117024000, 104523859440, 104523859440] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 49 4 38410772400 = 24443218800 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 49 4 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 49 4 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 49 4 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 49 4 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 49 4 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 49 4 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 49 4 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 49 4 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 49 4 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 49 4 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 49 4 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 49 4 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 49 4 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 49 4 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 49 4 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 49 4 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 49 4 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 49 4 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 49 4 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 49 4 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 49 4 20 phases = true := by
  decide +kernel

theorem exactSample_49_4 :
    ramseyMaxGap ((49 : ℕ) : ℝ) 21 (((4 : ℕ) : ℝ)/10) =
      ((24443218800 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 49 4 (by decide) 24443218800 38410772400 phases ?_ phasesBound witnessGap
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
