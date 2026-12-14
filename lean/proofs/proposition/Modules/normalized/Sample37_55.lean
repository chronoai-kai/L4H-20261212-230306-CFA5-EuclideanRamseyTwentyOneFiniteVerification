import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 831402000 (.node 332560800 (.node 193993800 (.node 105814800 (.leaf 89535600) .empty) (.leaf 205405200)) (.node 543182640 (.leaf 387987600) (.leaf 646646000))) (.node 1018467450 (.node 984891600 (.node 952333200 (.leaf 872972100) .empty) (.leaf 1008767760)) (.node 1330243200 (.leaf 1163962800) (.leaf 1357956600))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 37 55 20951330400) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 2095133040 (.node 1829084400 (.node 1587222000 (.node 1531530000 (.leaf 1474352880) .empty) (.leaf 1629547920)) (.node 1880247600 (.leaf 1862340480) (.leaf 1939938000))) (.node 4822131600 (.node 2327925600 (.leaf 2198596400) (.leaf 4724319600)) (.node 4946841900 (.leaf 4888643760) (.leaf 4998193200))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 37 55 20951330400) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1396755360 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 37 55 20951330400) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 5461671600 (.node 5302497200 (.node 5237832600 (.node 5184925200 (.leaf 5092337250) .empty) (.leaf 5272066800)) (.node 5354228880 (.leaf 5320972800) (.leaf 5431826400))) (.node 6064858800 (.node 5561155600 (.leaf 5487253200) (.leaf 5819814000)) (.node 6401795400 (.leaf 6285399120) (.leaf 6484935600))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 37 55 20951330400) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 7371764400 (.node 6817496400 (.node 6715170000 (.node 6666332400 (.leaf 6634587960) .empty) (.leaf 6750984240)) (.node 7216569360 (.leaf 7113106000) (.leaf 7301221200))) (.node 7657650000 (.node 7565758200 (.leaf 7482618000) (.leaf 7610526000)) (.node 7711253550 (.leaf 7682154480) (.leaf 7815178800))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 37 55 20951330400) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 6595789200 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 37 55 20951330400) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 5043838800 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 37 55 20951330400) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 8794385600 (.node 8505882000 (.node 8406398000 (.node 8147739600 (.leaf 7936110000) .empty) (.leaf 8480300400)) (.node 8665056400 (.leaf 8535727200) (.leaf 8782628400))) (.node 9182373200 (.node 9020711700 (.node 8923714800 (.leaf 8812861200) .empty) (.leaf 9145422000)) (.node 9389299920 (.leaf 9311702400) (.leaf 9401238000))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 37 55 20951330400) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 10064854800 (.node 9777287520 (.node 9517107600 (.node 9505696200 (.leaf 9477982800) .empty) (.leaf 9699690000)) (.node 9854885040 (.leaf 9790981200) (.leaf 10010080080))) (.node 10242872640 (.node 10184674500 (.leaf 10143104400) (.leaf 10217006800)) (.node 10330169850 (.leaf 10296594000) (.leaf 10338728400))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 37 55 20951330400) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 9417517200 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 37 55 20951330400) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 11406835440 (.node 11140786800 (.node 10898924400 (.node 10708457760 (.leaf 10598187600) .empty) (.leaf 10941250320)) (.node 11191950000 (.leaf 11174042880) (.leaf 11251640400))) (.node 11533813200 (.node 11473347600 (.leaf 11445634200) (.leaf 11510298800)) (.node 11768957200 (.leaf 11639628000) (.leaf 11785123350))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 37 55 20951330400) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 12380331600 (.node 12105213120 (.node 12027615600 (.node 11930618700 (.leaf 11898286400) .empty) (.leaf 12087306000)) (.node 12190978800 (.leaf 12138469200) (.leaf 12286274000))) (.node 12609597000 (.node 12445448400 (.leaf 12415603200) (.leaf 12493200720)) (.node 12803590800 (.leaf 12637310400) (.leaf 12958785840))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 37 55 20951330400) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 11872420560 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 37 55 20951330400) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 10475665200 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 37 55 20951330400) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 7856748900 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 37 55 20951330400) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 14133834000 (.node 13579566000 (.node 13340804400 (.node 13136151600 (.leaf 13094581500) .empty) (.leaf 13385572200)) (.node 13650109200 (.leaf 13634992800) (.leaf 13734761040))) (.node 14404039650 (.node 14258544300 (.node 14236160400 (.leaf 14200346160) .empty) (.leaf 14355541200)) (.node 14549535000 (.leaf 14496627600) (.leaf 14583769200))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 37 55 20951330400) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 15390174800 (.node 14872858000 (.node 14743528800 (.node 14665931280 (.leaf 14632675200) .empty) (.leaf 14857642800)) (.node 15131516400 (.leaf 15002187200) (.leaf 15247912680))) (.node 15630357600 (.node 15519504000 (.leaf 15405390000) (.leaf 15597101520)) (.node 15766405200 (.leaf 15713497800) (.leaf 15858993150))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 37 55 20951330400) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 14614199600 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 37 55 20951330400) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 16877460600 (.node 16612923600 (.node 16129198800 (.node 16062686640 (.leaf 16026872400) .empty) (.leaf 16528271760)) (.node 16683466800 (.leaf 16628040000) (.leaf 16724307600))) (.node 17168451300 (.node 16993856880 (.leaf 16922228400) (.leaf 17126881200)) (.node 17459442000 (.leaf 17247812400) (.leaf 17625722400))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 37 55 20951330400) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 18364746400 (.node 17976758800 (.node 17817584400 (.node 17792002800 (.leaf 17769832080) .empty) (.leaf 17847429600)) (.node 18235417200 (.leaf 18124563600) (.leaf 18332414100))) (.node 18623404800 (.node 18477909450 (.leaf 18390612240) (.leaf 18494075600)) (.node 18712940400 (.leaf 18701002320) (.leaf 18729219600))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 37 55 20951330400) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 17653435800 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 37 55 20951330400) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 16004488500 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 37 55 20951330400) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 19364108400 (.node 19071082800 (.node 18856197360 (.node 18817398600 (.leaf 18789685200) .empty) (.leaf 19011392400)) (.node 19122246000 (.leaf 19088989920) (.leaf 19321782480))) (.node 19787367600 (.node 19650430800 (.leaf 19554575040) (.leaf 19664845200)) (.node 19966438800 (.leaf 19924304400) (.leaf 20020160160))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 37 55 20951330400) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 20757336600 (.node 20452489200 (.node 20252952720 (.node 20210626800 (.leaf 20198178000) .empty) (.leaf 20408147760)) (.node 20485745280 (.leaf 20472051600) (.leaf 20718537840))) (.node 20873732880 (.node 20845515600 (.leaf 20785050000) (.leaf 20861794800)) (.node 21080659600 (.leaf 20951330400) (.leaf 21096825750))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 37 55 20951330400) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 20119928400 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 37 55 20951330400) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 21757150800 (.node 21468647200 (.node 21339318000 (.node 21257636400 (.leaf 21242321100) .empty) (.leaf 21450171600)) (.node 21597976400 (.leaf 21480404400) (.leaf 21727305600))) (.node 22115293200 (.node 21856634800 (.leaf 21782732400) (.leaf 21921299400)) (.node 22406283900 (.leaf 22326922800) (.leaf 22447854000))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 37 55 20951330400) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 23445536400 (.node 22891268400 (.node 22697274600 (.node 22652506800 (.leaf 22580878320) .empty) (.leaf 22780414800)) (.node 23046463440 (.leaf 22961811600) (.leaf 23149926800))) (.node 23667243600 (.node 23547862800 (.leaf 23512048560) (.leaf 23596700400)) (.node 23861237400 (.leaf 23778097200) (.leaf 23944377600))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 37 55 20951330400) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 22551779250 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 37 55 20951330400) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 21117610800 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 37 55 20951330400) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 18752734000 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 37 55 20951330400) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 13015220400 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 37 55 20951330400) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 24908803920 (.node 24572548000 (.node 24198174000 (.node 24184560400 (.leaf 24055231200) .empty) (.leaf 24443218800)) (.node 24717092400 (.leaf 24701877200) (.leaf 24831206400))) (.node 25078107600 (.node 24990966000 (.node 24960535600 (.leaf 24942060000) .empty) (.leaf 25025200200)) (.node 25219194000 (.leaf 25170695550) (.leaf 25264839600))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 37 55 20951330400) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 25995169200 (.node 25696717200 (.node 25440901200 (.node 25374389040 (.leaf 25338574800) .empty) (.leaf 25538713200)) (.node 25801175400 (.leaf 25790965200) (.leaf 25939742400))) (.node 26480153700 (.node 26253827600 (.leaf 26150364240) (.leaf 26438583600)) (.node 26592073200 (.leaf 26559514800) (.leaf 26615949360))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 37 55 20951330400) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 25316190900 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 37 55 20951330400) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 27469522080 (.node 27081534480 (.node 26965138200 (.node 26937424800 (.leaf 26771144400) .empty) (.leaf 27003936960)) (.node 27236729520 (.leaf 27194403600) (.leaf 27436266000))) (.node 27805778000 (.node 27547119600 (.leaf 27487429200) (.leaf 27702314640)) (.node 28040922000 (.leaf 27935107200) (.leaf 28064436400))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 37 55 20951330400) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 28905076200 (.node 28633484880 (.node 28400692320 (.node 28382785200 (.leaf 28323094800) .empty) (.leaf 28433948400)) (.node 28731502800 (.leaf 28675810800) (.leaf 28866277440))) (.node 29254265040 (.node 29099070000 (.leaf 28932789600) (.leaf 29244565350)) (.node 29310699600 (.leaf 29278141200) (.leaf 29331862560))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 37 55 20951330400) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 28167899760 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 37 55 20951330400) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 26625649050 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 37 55 20951330400) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 30096752400 (.node 29875045200 (.node 29719850160 (.node 29431630800 (.leaf 29390060700) .empty) (.leaf 29783754000)) (.node 30057627600 (.leaf 29930472000) (.leaf 30069039000))) (.node 30263032800 (.node 30173497200 (.leaf 30157218000) (.leaf 30185435280)) (.node 30331501200 (.leaf 30324294000) (.leaf 30429313200))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 37 55 20951330400) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 31094434800 (.node 30909678800 (.node 30792106800 (.node 30651020400 (.leaf 30605374800) .empty) (.leaf 30845014200)) (.node 31039008000 (.leaf 30961410480) (.leaf 31068853200))) (.node 31863481650 (.node 31426995600 (.leaf 31168337200) (.leaf 31717986300)) (.node 31964209200 (.leaf 31892580720) (.leaf 32008977000))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 37 55 20951330400) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 30554023500 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 37 55 20951330400) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 32823750960 (.node 32424678000 (.node 32322351600 (.node 32273514000 (.leaf 32202970800) .empty) (.leaf 32358165840)) (.node 32720287600 (.leaf 32474562120) (.leaf 32757238800))) (.node 33172939800 (.node 32978946000 (.leaf 32908402800) (.leaf 33089799600)) (.node 33264831600 (.leaf 33217707600) (.leaf 33289336080))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 37 55 20951330400) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 34272238000 (.node 34087482000 (.node 33754921200 (.node 33463930500 (.leaf 33422360400) .empty) (.leaf 34013579600)) (.node 34142908800 (.leaf 34113063600) (.leaf 34220506320))) (.node 34627893300 (.node 34389810000 (.leaf 34336902600) (.leaf 34530896400)) (.node 34850415600 (.leaf 34752603600) (.leaf 34857622800))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 37 55 20951330400) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 33318435150 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 37 55 20951330400) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 32092117200 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 37 55 20951330400) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 29357728400 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 37 55 20951330400) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 35462066640 (.node 35112877800 (.node 35024698800 (.node 35008419600 (.leaf 34996481520) .empty) (.leaf 35085164400)) (.node 35306871600 (.leaf 35124289200) (.leaf 35398162800))) (.node 35824188400 (.node 35750286000 (.node 35672036400 (.leaf 35617261680) .empty) (.leaf 35791856100)) (.node 35871217200 (.leaf 35850054240) (.leaf 35903775600))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 37 55 20951330400) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 36781224480 (.node 36315639360 (.node 36249127200 (.node 36082846800 (.leaf 35937351450) .empty) (.leaf 36276840600)) (.node 36548431920 (.leaf 36506106000) (.leaf 36747968400))) (.node 37117480400 (.node 36858822000 (.leaf 36799131600) (.leaf 37014017040)) (.node 37246809600 (.leaf 37140994800) (.leaf 37376138800))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 37 55 20951330400) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 35927651760 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 37 55 20951330400) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 37893455600 (.node 37694487600 (.node 37537800300 (.node 37505468000 (.leaf 37479602160) .empty) (.leaf 37634797200)) (.node 37745650800 (.leaf 37712394720) (.leaf 37798160400))) (.node 38100382320 (.node 37987513200 (.leaf 37945187280) (.leaf 38022784800)) (.node 38244492000 (.leaf 38216778600) (.leaf 38410772400))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 37 55 20951330400) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 39257290800 (.node 38928089200 (.node 38701763100 (.node 38622402000 (.leaf 38589843600) .empty) (.leaf 38743333200)) (.node 39186747600 (.leaf 38947986000) (.leaf 39242174400))) (.node 39807527760 (.node 39390951600 (.leaf 39341942640) (.leaf 39741015600)) (.node 39865725900 (.leaf 39843342000) (.leaf 39917077200))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 37 55 20951330400) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 38565967440 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 37 55 20951330400) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 37392304950 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 37 55 20951330400) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 40464824400 (.node 40221381200 (.node 40156716600 (.node 40103809200 (.leaf 40011221250) .empty) (.leaf 40190950800)) (.node 40273112880 (.leaf 40239856800) (.leaf 40350710400))) (.node 40997356400 (.node 40609368800 (.leaf 40480039600) (.leaf 40738698000)) (.node 41126685600 (.leaf 41087886840) (.leaf 41204283120))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 37 55 20951330400) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 42331489200 (.node 42135453360 (.node 41669868240 (.node 41634054000 (.leaf 41320679400) .empty) (.leaf 41736380400)) (.node 42235221600 (.leaf 42220105200) (.leaf 42290648400))) (.node 42601038480 (.node 42484642200 (.leaf 42401502000) (.leaf 42529410000)) (.node 42734062800 (.leaf 42630137550) (.leaf 42775632900))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 37 55 20951330400) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 41237539200 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 37 55 20951330400) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 43701512400 (.node 43399184400 (.node 43325282000 (.node 43260617400 (.leaf 43066623600) .empty) (.leaf 43377013680)) (.node 43454611200 (.leaf 43424766000) (.leaf 43583940400))) (.node 43924280400 (.node 43731745200 (.leaf 43713269600) (.leaf 43842598800)) (.node 44085091050 (.leaf 43939595700) (.leaf 44101257200))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 37 55 20951330400) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 44928964080 (.node 44424580200 (.node 44336401200 (.node 44320122000 (.leaf 44308183920) .empty) (.leaf 44396866800)) (.node 44696171520 (.leaf 44463378960) (.leaf 44729427600))) (.node 45161756640 (.node 44983738800 (.leaf 44971290000) (.leaf 45061988400)) (.node 45257612400 (.leaf 45215478000) (.leaf 45394549200))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 37 55 20951330400) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 44230586400 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 37 55 20951330400) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 42854994000 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 37 55 20951330400) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 39962722800 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 37 55 20951330400) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 34918884000 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 37 55 20951330400) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 23977633680 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 37 55 20951330400) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (37 * maximumGapScale : ℕ) 21
      (55 * (maximumGapScale / 10) : ℕ) 15131516400 =
      [0, 0, 2327925600, 4655851200, 4655851200, 6983776800, 6983776800, 11639628000, 11639628000, 32590958400, 32590958400, 34918884000, 34918884000, 41902660800, 41902660800, 51214363200, 51214363200, 58198140000, 58198140000, 79149470400, 79149470400] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 37 55 15131516400 = 20951330400 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 37 55 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 37 55 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 37 55 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 37 55 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 37 55 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 37 55 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 37 55 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 37 55 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 37 55 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 37 55 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 37 55 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 37 55 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 37 55 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 37 55 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 37 55 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 37 55 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 37 55 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 37 55 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 37 55 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 37 55 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 37 55 20 phases = true := by
  decide +kernel

theorem exactSample_37_55 :
    ramseyMaxGap ((37 : ℕ) : ℝ) 21 (((55 : ℕ) : ℝ)/10) =
      ((20951330400 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 37 55 (by decide) 20951330400 15131516400 phases ?_ phasesBound witnessGap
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
