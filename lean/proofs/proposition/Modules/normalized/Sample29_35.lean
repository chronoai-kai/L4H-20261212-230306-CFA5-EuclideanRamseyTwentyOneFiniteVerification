import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 387987600 (.node 232792560 (.node 166280400 (.node 129329200 (.leaf 68468400) .empty) (.leaf 193993800)) (.node 290990700 (.leaf 268606800) (.leaf 332560800))) (.node 698377680 (.node 479278800 (.leaf 436486050) (.leaf 529074000)) (.node 775975200 (.leaf 740703600) (.leaf 831402000))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 29 35 16295479200) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 1422621200 (.node 1018467450 (.node 997682400 (.node 984891600 (.leaf 952333200) .empty) (.leaf 1008767760)) (.node 1357956600 (.leaf 1163962800) (.leaf 1396755360))) (.node 1662804000 (.node 1600448850 (.leaf 1531530000) (.leaf 1629547920)) (.node 1701176400 (.leaf 1681279600) (.leaf 1745944200))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 29 35 16295479200) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 872972100 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 29 35 16295479200) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 2433740400 (.node 2161645200 (.node 2069267200 (.node 1939938000 (.leaf 1862340480) .empty) (.leaf 2095133040)) (.node 2327925600 (.leaf 2182430250) (.leaf 2417461200))) (.node 2521919400 (.node 2457254800 (.leaf 2444321880) (.leaf 2494206000)) (.node 2715913200 (.leaf 2645370000) (.leaf 2764411650))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 29 35 16295479200) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 3218014800 (.node 3068629200 (.node 3001798800 (.node 2909907000 (.leaf 2856999600) .empty) (.leaf 3026303280)) (.node 3133746000 (.leaf 3103900800) (.leaf 3159327600))) (.node 3491888400 (.node 3336693360 (.leaf 3312817200) (.leaf 3362559200)) (.node 3750546800 (.leaf 3628825200) (.leaf 3802278480))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 29 35 16295479200) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 2826766800 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 29 35 16295479200) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 1829084400 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 29 35 16295479200) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 4423058640 (.node 4039635600 (.node 4009205200 (.node 3990729600 (.leaf 3957473520) .empty) (.leaf 4029102000)) (.node 4190266080 (.leaf 4073869800) (.leaf 4267863600))) (.node 4655851200 (.node 4526522000 (.leaf 4450446000) (.leaf 4550036400)) (.node 4761666000 (.leaf 4745386800) (.leaf 4822131600))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 29 35 16295479200) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 5487253200 (.node 5237832600 (.node 5084679600 (.node 5043838800 (.leaf 4973295600) .empty) (.leaf 5154692400)) (.node 5354228880 (.leaf 5302497200) (.leaf 5461671600))) (.node 11805908400 (.node 5819814000 (.leaf 5509423920) (.leaf 11717225520)) (.node 11930618700 (.leaf 11872420560) (.leaf 11981970000))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 29 35 16295479200) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 4888643760 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 29 35 16295479200) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 12544932400 (.node 12338005680 (.node 12138469200 (.node 12105213120 (.leaf 12087306000) .empty) (.leaf 12190978800)) (.node 12471030000 (.leaf 12392780400) (.leaf 12512600100))) (.node 13015220400 (.node 12609597000 (.leaf 12570798240) (.leaf 12803590800)) (.node 13094581500 (.leaf 13036383360) (.leaf 13191578400))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 29 35 16295479200) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 13676562900 (.node 13519875600 (.node 13424370960 (.node 13320907600 (.leaf 13269175920) .empty) (.leaf 13468712400)) (.node 13634992800 (.leaf 13579566000) (.leaf 13661247600))) (.node 13838224400 (.node 13734761040 (.leaf 13698946800) (.leaf 13773559800)) (.node 14200346160 (.leaf 14096882800) (.leaf 14258544300))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 29 35 16295479200) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 13226850000 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 29 35 16295479200) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 12027615600 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 29 35 16295479200) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 3824449200 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 29 35 16295479200) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 14798955600 (.node 14614199600 (.node 14466394800 (.node 14415231600 (.leaf 14355541200) .empty) (.leaf 14510736240)) (.node 14708257200 (.leaf 14665931280) (.leaf 14743528800))) (.node 15131516400 (.node 14898723840 (.leaf 14840525700) (.leaf 14919886800)) (.node 15343146000 (.leaf 15325510200) (.leaf 15364308960))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 29 35 16295479200) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 15847801200 (.node 15597101520 (.node 15519504000 (.node 15464077200 (.leaf 15422507100) .empty) (.leaf 15542326800)) (.node 15778162400 (.leaf 15744128400) (.leaf 15796638000))) (.node 16004488500 (.node 15946290360 (.leaf 15907491600) (.leaf 15953137200)) (.node 16217881680 (.leaf 16129198800) (.leaf 16363947600))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 29 35 16295479200) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 15390174800 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 29 35 16295479200) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 16838661840 (.node 16586469900 (.node 16528271760 (.node 16489473000 (.leaf 16461759600) .empty) (.leaf 16564086000)) (.node 16683466800 (.leaf 16628040000) (.leaf 16824553200))) (.node 17168451300 (.node 17036182800 (.leaf 16993856880) (.leaf 17071454400)) (.node 17247812400 (.leaf 17214397200) (.leaf 17280370800))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 29 35 16295479200) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 17925027120 (.node 17692234560 (.node 17459442000 (.node 17313946650 (.leaf 17304246960) .empty) (.leaf 17653435800)) (.node 17750432700 (.leaf 17718100400) (.leaf 17895928050))) (.node 18157819680 (.node 18041423400 (.leaf 17996655600) (.leaf 18124563600)) (.node 18364746400 (.leaf 18235417200) (.leaf 18390612240))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 29 35 16295479200) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 17293161600 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 29 35 16295479200) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 16424808400 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 29 35 16295479200) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 18940849200 (.node 18789685200 (.node 18712940400 (.node 18623404800 (.leaf 18477909450) .empty) (.leaf 18752734000)) (.node 18856197360 (.leaf 18817398600) (.leaf 18892011600))) (.node 19122246000 (.node 19059890850 (.leaf 19011392400) (.leaf 19102683600)) (.node 19205386200 (.leaf 19152478800) (.leaf 19297278000))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 29 35 16295479200) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 19641872250 (.node 19528709200 (.node 19454806800 (.node 19399380000 (.leaf 19364108400) .empty) (.leaf 19513494000)) (.node 19621087200 (.leaf 19608296400) (.leaf 19632172560))) (.node 20119928400 (.node 19924304400 (.leaf 19787367600) (.leaf 20046026000)) (.node 20286208800 (.leaf 20252952720) (.leaf 20304684400))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 29 35 16295479200) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 19321782480 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 29 35 16295479200) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 20845515600 (.node 20563342800 (.node 20452489200 (.node 20369349000 (.leaf 20335114800) .empty) (.leaf 20485745280)) (.node 20767546800 (.leaf 20718537840) (.leaf 20822001200))) (.node 21117610800 (.node 21040866000 (.leaf 20951330400) (.leaf 21057145200)) (.node 21268774800 (.leaf 21184122960) (.leaf 21339318000))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 29 35 16295479200) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 22115293200 (.node 21649708080 (.node 21533311800 (.leaf 21480404400) (.leaf 21597976400)) (.node 21782732400 (.leaf 21757150800) (.leaf 21804903120))) (.node 22632610000 (.node 22447854000 (.leaf 22425683280) (.leaf 22473435600)) (.node 22850427600 (.leaf 22697274600) (.leaf 22891268400))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 29 35 16295479200) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 21450171600 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 29 35 16295479200) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 20324581200 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 29 35 16295479200) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 18457124400 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 29 35 16295479200) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 14300114400 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 29 35 16295479200) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 23512048560 (.node 23189720400 (.node 23112975600 (.node 23073850800 (.leaf 23046463440) .empty) (.leaf 23173441200)) (.node 23385070800 (.leaf 23279256000) (.leaf 23484661200))) (.node 23895471600 (.node 23744841120 (.leaf 23667243600) (.leaf 23861237400)) (.node 23925902000 (.leaf 23906005200) (.leaf 23944377600))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 29 35 16295479200) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 24775779600 (.node 24306282000 (.node 24132828720 (.node 24110658000 (.leaf 24085076400) .empty) (.leaf 24184560400)) (.node 24443218800 (.leaf 24320696400) (.leaf 24572548000))) (.node 24960535600 (.node 24831206400 (.leaf 24801361200) (.leaf 24908803920)) (.node 25078107600 (.leaf 25025200200) (.leaf 25108340400))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 29 35 16295479200) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 23977633680 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 29 35 16295479200) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 25839974160 (.node 25517646000 (.node 25440901200 (.node 25374389040 (.leaf 25289737200) .empty) (.leaf 25501366800)) (.node 25752676950 (.leaf 25607181600) (.leaf 25773462000))) (.node 26106022800 (.node 25995169200 (.leaf 25865840000) (.leaf 26072766720)) (.node 26233930800 (.leaf 26189163000) (.leaf 26253827600))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 29 35 16295479200) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 26926339440 (.node 26538351840 (.node 26403577200 (.node 26334658350 (.leaf 26305559280) .empty) (.leaf 26512486000)) (.node 26771144400 (.leaf 26577150600) (.leaf 26916639750))) (.node 27029802800 (.node 26950215600 (.leaf 26937424800) (.leaf 26982774000)) (.node 27103705200 (.leaf 27045018000) (.leaf 27159132000))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 29 35 16295479200) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 26272303200 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 29 35 16295479200) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 25219194000 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 29 35 16295479200) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 27666500400 (.node 27498621150 (.node 27406033200 (.node 27353125800 (.leaf 27236729520) .empty) (.leaf 27455828400)) (.node 27617662800 (.leaf 27547119600) (.leaf 27644116500))) (.node 27805778000 (.node 27741113400 (.leaf 27702314640) (.leaf 27768826800)) (.node 27873846000 (.leaf 27866638800) (.leaf 27935107200))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 29 35 16295479200) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 28433948400 (.node 28277449200 (.node 28167899760 (.node 28101387600 (.leaf 28080602550) .empty) (.leaf 28226097900)) (.node 28382785200 (.leaf 28323094800) (.leaf 28400692320))) (.node 28840411600 (.node 28766509200 (.leaf 28633484880) (.leaf 28808079300)) (.node 28905076200 (.leaf 28866277440) (.leaf 29099070000))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 29 35 16295479200) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 28012704720 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 29 35 16295479200) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 29764191600 (.node 29487057600 (.node 29390060700 (.node 29310699600 (.leaf 29278141200) .empty) (.leaf 29448258840)) (.node 29616386800 (.leaf 29522329200) (.leaf 29719850160))) (.node 29972042100 (.node 29930472000 (.leaf 29875045200) (.leaf 29956726800)) (.node 30030240240 (.leaf 29994426000) (.leaf 30069039000))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 29 35 16295479200) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 30710710800 (.node 30495825360 (.node 30340630320 (.leaf 30133703600) (.leaf 30392362000)) (.node 30595593600 (.leaf 30554023500) (.leaf 30651020400))) (.node 30961410480 (.node 30780349600 (.leaf 30761874000) (.leaf 30806215440)) (.node 31039008000 (.leaf 31016185200) (.leaf 31094434800))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 29 35 16295479200) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 30096752400 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 29 35 16295479200) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 29265350400 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 29 35 16295479200) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 27194403600 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 29 35 16295479200) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 31759556400 (.node 31638625200 (.node 31426995600 (.node 31215366000 (.leaf 31194203040) .empty) (.leaf 31620989400)) (.node 31685654000 (.leaf 31659788160) (.leaf 31717986300))) (.node 32073641600 (.node 31837806000 (.leaf 31814983200) (.leaf 31892580720)) (.node 32143280400 (.leaf 32092117200) (.leaf 32202970800))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 29 35 16295479200) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 32859565200 (.node 32720287600 (.node 32461629200 (.node 32358165840 (.leaf 32299967700) .empty) (.leaf 32513360880)) (.node 32784952200 (.leaf 32757238800) (.leaf 32823750960))) (.node 33120032400 (.node 32923519200 (.leaf 32881949100) (.leaf 32978946000)) (.node 33289336080 (.leaf 33134141040) (.leaf 33331662000))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 29 35 16295479200) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 32248616400 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 29 35 16295479200) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 34013579600 (.node 33588640800 (.node 33543291600 (.node 33509876400 (.leaf 33463930500) .empty) (.leaf 33575850000)) (.node 33948915000 (.leaf 33754921200) (.leaf 33987713760))) (.node 34220506320 (.node 34087482000 (.leaf 34045911900) (.leaf 34191407250)) (.node 34420042800 (.leaf 34292134800) (.leaf 34453298880))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 29 35 16295479200) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 34987352400 (.node 34773388650 (.node 34686091440 (.node 34627893300 (.leaf 34530896400) .empty) (.leaf 34752603600)) (.node 34918884000 (.leaf 34841286480) (.leaf 34980145200))) (.node 35151676560 (.node 35085164400 (.leaf 35048213200) (.leaf 35112877800)) (.node 35236328400 (.leaf 35187490800) (.leaf 35306871600))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 29 35 16295479200) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 34471206000 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 29 35 16295479200) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 33366933600 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 29 35 16295479200) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 35808973200 (.node 35617261680 (.node 35447958000 (.node 35417725200 (.leaf 35398162800) .empty) (.leaf 35500865400)) (.node 35694859200 (.leaf 35659587600) (.leaf 35750286000))) (.node 35927651760 (.node 35903775600 (.leaf 35824188400) (.leaf 35916566400)) (.node 36082846800 (.leaf 35937351450) (.leaf 36199243080))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 29 35 16295479200) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 36747968400 (.node 36581688000 (.node 36519332850 (.node 36341505200 (.leaf 36276840600) .empty) (.leaf 36548431920)) (.node 36620060400 (.leaf 36600163600) (.leaf 36664828200))) (.node 37063026000 (.node 36858822000 (.leaf 36781224480) (.leaf 37014017040)) (.node 37246809600 (.leaf 37117480400) (.leaf 37336345200))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 29 35 16295479200) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 36219783600 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 29 35 16295479200) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 37945187280 (.node 37745650800 (.node 37564254000 (.node 37479602160 (.leaf 37413090000) .empty) (.leaf 37634797200)) (.node 37828791000 (.leaf 37775883600) (.leaf 37893455600))) (.node 38281443200 (.node 38052630000 (.leaf 38022784800) (.leaf 38078211600)) (.node 38533294800 (.leaf 38410772400) (.leaf 38721162480))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 29 35 16295479200) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 39186747600 (.node 38928089200 (.node 38876357520 (.leaf 38768914800) (.leaf 38909613600)) (.node 38992753800 (.leaf 38958519600) (.leaf 39109150080))) (.node 39408454800 (.node 39341942640 (.leaf 39257290800) (.leaf 39369330000)) (.node 39485199600 (.leaf 39468920400) (.leaf 39574735200))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 29 35 16295479200) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 38743333200 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 29 35 16295479200) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 37352624400 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 29 35 16295479200) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 35355370050 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 29 35 16295479200) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 31136004900 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 29 35 16295479200) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 22961811600 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 29 35 16295479200) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (29 * maximumGapScale : ℕ) 21
      (35 * (maximumGapScale / 10) : ℕ) 39574735200 =
      [0, 0, 3491888400, 3491888400, 4655851200, 9311702400, 9311702400, 10475665200, 10475665200, 19787367600, 19787367600, 23279256000, 23279256000, 39574735200, 39574735200, 48886437600, 48886437600, 64017954000, 64017954000, 66345879600, 66345879600] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 29 35 39574735200 = 16295479200 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 29 35 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 29 35 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 29 35 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 29 35 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 29 35 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 29 35 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 29 35 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 29 35 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 29 35 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 29 35 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 29 35 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 29 35 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 29 35 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 29 35 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 29 35 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 29 35 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 29 35 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 29 35 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 29 35 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 29 35 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 29 35 20 phases = true := by
  decide +kernel

theorem exactSample_29_35 :
    ramseyMaxGap ((29 : ℕ) : ℝ) 21 (((35 : ℕ) : ℝ)/10) =
      ((16295479200 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 29 35 (by decide) 16295479200 39574735200 phases ?_ phasesBound witnessGap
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
