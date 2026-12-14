import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 999638640 (.node 698377680 (.node 359770320 (.node 181060880 (.leaf 77597520) .empty) (.leaf 424504080)) (.node 764889840 (.leaf 740703600) (.leaf 853572720))) (.node 1629547920 (.node 1319157840 (.node 1310989680 (.leaf 1121636880) .empty) (.leaf 1526084560)) (.node 1862340480 (.leaf 1696060080) (.leaf 1891439550))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 41 47 22215061440) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 2560718160 (.node 2194901280 (.node 2028620880 (.node 1939938000 (.leaf 1920538620) .empty) (.leaf 2095133040)) (.node 2327925600 (.leaf 2198596400) (.leaf 2361181680))) (.node 3292351920 (.node 3099816720 (.leaf 2871108240) (.leaf 3207364160)) (.node 3543620080 (.leaf 3491888400) (.leaf 3624912720))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 41 47 22215061440) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1901139240 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 41 47 22215061440) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 4423058640 (.node 3918674760 (.node 3879876000 (.node 3870176310 (.leaf 3841077240) .empty) (.leaf 3899275380)) (.node 4126777200 (.leaf 3957473520) (.leaf 4216131920))) (.node 4602129840 (.node 4552387840 (.leaf 4507710480) (.leaf 4556082960)) (.node 4722363360 (.leaf 4655851200) (.leaf 4745386800))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 41 47 22215061440) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 5470625160 (.node 5269577040 (.node 5175157680 (.node 5121436320 (.leaf 5031900720) .empty) (.leaf 5221204560)) (.node 5461671600 (.leaf 5318414640) (.leaf 5463778320))) (.node 5819814000 (.node 5604928560 (.leaf 5561155600) (.leaf 5664618960)) (.node 5858612760 (.leaf 5848913070) (.leaf 5878012140))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 41 47 22215061440) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 4888643760 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 41 47 22215061440) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 3745843920 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 41 47 22215061440) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 6906179280 (.node 6285399120 (.node 6152374800 (.node 6038912880 (.leaf 5936210280) .empty) (.leaf 6233667440)) (.node 6440594160 (.leaf 6334408080) (.leaf 6614047440))) (.node 7578691120 (.node 7416105840 (.node 7216569360 (.leaf 7083545040) .empty) (.leaf 7449361920)) (.node 7682154480 (.leaf 7582386240) (.leaf 7748666640))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 41 47 22215061440) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 8613324720 (.node 8123235120 (.node 7876148280 (.node 7856748900 (.leaf 7837349520) .empty) (.leaf 7914947040)) (.node 8458129680 (.leaf 8274717360) (.leaf 8509861360))) (.node 8923714800 (.node 8679836880 (.leaf 8655650640) (.leaf 8768519760)) (.node 9036583920 (.leaf 9012397680) (.leaf 9078909840))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 41 47 22215061440) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 7798550760 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 41 47 22215061440) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 9893683800 (.node 9816086280 (.node 9777287520 (.node 9417517200 (.leaf 9234104880) .empty) (.leaf 9798450480)) (.node 9854885040 (.leaf 9835485660) (.leaf 9864584730))) (.node 10242872640 (.node 10010080080 (.leaf 9943567920) (.leaf 10109848320)) (.node 10442409120 (.leaf 10276128720) (.leaf 10475665200))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 41 47 22215061440) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 11653321680 (.node 11357826480 (.node 11078187120 (.node 10786055280 (.leaf 10608689520) .empty) (.leaf 11251640400)) (.node 11458567120 (.leaf 11406835440) (.leaf 11539859760))) (.node 11833621800 (.node 11794823040 (.leaf 11756024280) (.leaf 11814222420)) (.node 11872420560 (.leaf 11843321490) (.leaf 11944049040))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 41 47 22215061440) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 10503052560 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 41 47 22215061440) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 9182373200 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 41 47 22215061440) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 5897411520 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 41 47 22215061440) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 12803590800 (.node 12373819920 (.node 12228456240 (.node 12131078960 (.leaf 12087306000) .empty) (.leaf 12230562960)) (.node 12517076880 (.leaf 12422657520) (.leaf 12660333840))) (.node 13146653520 (.node 13036383360 (.node 12969871200 (.leaf 12946847760) .empty) (.leaf 13136151600)) (.node 13269175920 (.leaf 13184524080) (.leaf 13476102640))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 41 47 22215061440) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 14148614480 (.node 13851157320 (.node 13812358560 (.node 13792959180 (.leaf 13734761040) .empty) (.leaf 13822058250)) (.node 13946390640 (.leaf 13889956080) (.leaf 14045151120))) (.node 14665931280 (.node 14399882640 (.leaf 14200346160) (.leaf 14484870400)) (.node 15015120120 (.leaf 14821126320) (.leaf 15157382240))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 41 47 22215061440) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 13565457360 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 41 47 22215061440) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 15800795010 (.node 15663613680 (.node 15497333280 (.node 15493638160 (.leaf 15364308960) .empty) (.leaf 15597101520)) (.node 15771695940 (.leaf 15752296560) (.leaf 15791095320))) (.node 16117461360 (.node 15996174480 (.leaf 15829894080) (.leaf 16062686640)) (.node 16381244880 (.leaf 16166150000) (.leaf 16692595920))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 41 47 22215061440) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 17713397520 (.node 17267730480 (.node 16993856880 (.node 16951530960 (.leaf 16927344720) .empty) (.leaf 17259905520)) (.node 17511173680 (.leaf 17332464240) (.leaf 17614637040))) (.node 17808630840 (.node 17769832080 (.leaf 17750432700) (.leaf 17779531770)) (.node 17847429600 (.leaf 17842865040) (.leaf 17925027120))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 41 47 22215061440) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 16838661840 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 41 47 22215061440) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 15331052880 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 41 47 22215061440) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 18623404800 (.node 18357356160 (.node 18183685520 (.node 18170071920 (.leaf 18157819680) .empty) (.leaf 18191075760)) (.node 18475264080 (.leaf 18390612240) (.leaf 18523636560))) (.node 19285968240 (.node 19114855760 (.leaf 18856197360) (.leaf 19166587440)) (.node 19572482160 (.leaf 19429225200) (.leaf 19715739120))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 41 47 22215061440) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 39729930240 (.node 39652332720 (.node 39595898160 (.node 19787367600 (.leaf 19748568840) .empty) (.leaf 39632933340)) (.node 39691131480 (.leaf 39662032410) (.leaf 39725365680))) (.node 40073576400 (.node 39976831440 (.leaf 39807527760) (.leaf 40040320320)) (.node 40273112880 (.leaf 40239856800) (.leaf 40300500240))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 41 47 22215061440) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 19729169460 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 41 47 22215061440) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 41498336880 (.node 40997356400 (.node 40583502960 (.node 40505905440 (.leaf 40406137200) .empty) (.leaf 40738698000)) (.node 41311725840 (.leaf 41049088080) (.leaf 41454982800))) (.node 41631069480 (.node 41598239760 (.leaf 41592270720) (.leaf 41611670100)) (.node 41669868240 (.leaf 41640769170) (.leaf 41741496720))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 41 47 22215061440) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 43066623600 (.node 42767318880 (.node 42314524560 (.node 42171267600 (.leaf 42028010640) .empty) (.leaf 42601038480)) (.node 42933599280 (.leaf 42833831040) (.leaf 42981971760))) (.node 43287163920 (.node 43266160080 (.leaf 43099879680) (.leaf 43273550320)) (.node 43362905040 (.leaf 43299416160) (.leaf 43590406860))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 41 47 22215061440) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 41884753680 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 41 47 22215061440) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 40324844560 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 41 47 22215061440) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 18094330800 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 41 47 22215061440) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 12027615600 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 41 47 22215061440) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 44189505360 (.node 43842598800 (.node 43706803140 (.node 43687403760 (.leaf 43648605000) .empty) (.leaf 43743838320)) (.node 43997793840 (.leaf 43946062160) (.leaf 44124771600))) (.node 44618574000 (.node 44505704880 (.node 44463378960 (.leaf 44197330320) .empty) (.leaf 44529891120)) (.node 45291085840 (.leaf 44764639920) (.leaf 45339774480))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 41 47 22215061440) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 45914909040 (.node 45685539900 (.node 45656440830 (.node 45627341760 (.leaf 45461061360) .empty) (.leaf 45666140520)) (.node 45793622160 (.leaf 45704939280) (.leaf 45860134320))) (.node 46521755280 (.node 46126182960 (.leaf 45963597680) (.leaf 46299853600)) (.node 46791304560 (.leaf 46636109520) (.leaf 46972365440))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 41 47 22215061440) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 45394549200 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 41 47 22215061440) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 47644877280 (.node 47510845200 (.node 47308621360 (.node 47256889680 (.leaf 47129911920) .empty) (.leaf 47412084720)) (.node 47606078520 (.leaf 47567279760) (.leaf 47635177590))) (.node 47988523440 (.node 47891778480 (.leaf 47664276660) (.leaf 47981133200)) (.node 48272711760 (.leaf 48188059920) (.leaf 48310582320))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 41 47 22215061440) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 49369929840 (.node 48940158960 (.node 48653645040 (.node 48487364640 (.leaf 48420852480) .empty) (.leaf 48796902000)) (.node 49226672880 (.leaf 49083415920) (.leaf 49326156880))) (.node 49613914350 (.node 49513186800 (.leaf 49429620240) (.leaf 49584815280)) (.node 49643013420 (.leaf 49623614040) (.leaf 49656443760))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 41 47 22215061440) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 48321084240 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 41 47 22215061440) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 47057353200 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 41 47 22215061440) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 50848546320 (.node 50205595440 (.node 49998668720 (.node 49917376080 (.leaf 49803914160) .empty) (.leaf 50050400400)) (.node 50515985520 (.leaf 50379048720) (.leaf 50671180560))) (.node 51181107120 (.node 50981570640 (.node 50954183280 (.leaf 50929838960) .empty) (.leaf 51014826720)) (.node 51347387520 (.leaf 51214363200) (.leaf 51447155760))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 41 47 22215061440) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 51679948320 (.node 51602350800 (.node 51563552040 (.node 51545173680 (.leaf 51529317840) .empty) (.leaf 51592651110)) (.node 51641149560 (.leaf 51621750180) (.leaf 51658785360))) (.node 52378326000 (.node 52223130960 (.leaf 52039718640) (.leaf 52274862640)) (.node 52444838160 (.leaf 52420651920) (.leaf 52533521040))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 41 47 22215061440) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 51513667920 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 41 47 22215061440) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 53581087560 (.node 53206032880 (.node 53182518480 (.node 52999106160 (.leaf 52843911120) .empty) (.leaf 53193099960)) (.node 53542288800 (.leaf 53334000720) (.leaf 53571387870))) (.node 53708569200 (.node 53619886320 (.leaf 53600486940) (.leaf 53658685080)) (.node 53874849600 (.leaf 53775081360) (.leaf 53878544720))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 41 47 22215061440) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 55559824320 (.node 55223568400 (.node 54551056560 (.node 54240666480 (.leaf 54041130000) .empty) (.leaf 55171836720)) (.node 55418322960 (.leaf 55304861040) (.leaf 55521025560))) (.node 55792616880 (.node 55598623080 (.leaf 55579223700) (.leaf 55637421840)) (.node 55896080240 (.leaf 55806725520) (.leaf 55993457520))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 41 47 22215061440) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 54007873920 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 41 47 22215061440) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 52801585200 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 41 47 22215061440) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 49662412800 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 41 47 22215061440) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 56425335120 (.node 56236031280 (.node 56187658800 (.node 56138821200 (.leaf 56103006960) .empty) (.leaf 56232336160)) (.node 56335799520 (.leaf 56282078160) (.leaf 56402311680))) (.node 56855106000 (.node 56734872480 (.node 56711849040 (.leaf 56568592080) .empty) (.leaf 56801384640)) (.node 56904848000 (.leaf 56901152880) (.leaf 56949525360))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 41 47 22215061440) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 57577359840 (.node 57344567280 (.node 57241103920 (.node 57143726640 (.leaf 57034177200) .empty) (.leaf 57330458640)) (.node 57538561080 (.leaf 57499762320) (.leaf 57557960460))) (.node 57913615760 (.node 57616158600 (.leaf 57587059530) (.leaf 57832323120)) (.node 58164883920 (.leaf 57965347440) (.leaf 58357419120))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 41 47 22215061440) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 56998362960 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 41 47 22215061440) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 59517297840 (.node 59262334560 (.node 59129310240 (.node 59096054160 (.leaf 58896517680) .empty) (.leaf 59258639440)) (.node 59428614960 (.leaf 59362102800) (.leaf 59478499080))) (.node 59594895360 (.node 59556096600 (.leaf 59536697220) (.leaf 59565796290)) (.node 59827687920 (.leaf 59761175760) (.leaf 59931151280))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 41 47 22215061440) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 61478398800 (.node 60758858160 (.node 60692346000 (.node 60603663120 (.leaf 60335598960) .empty) (.leaf 60716532240)) (.node 61097465520 (.leaf 61032731760) (.leaf 61457235840))) (.node 61573632120 (.node 61534833360 (.leaf 61515433980) (.leaf 61544533050)) (.node 61607866320 (.leaf 61592010480) (.leaf 61612430880))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 41 47 22215061440) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 60138078000 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 41 47 22215061440) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 58586127600 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 41 47 22215061440) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 62288637840 (.node 62122357440 (.node 61922820960 (.node 61859332080 (.leaf 61690028400) .empty) (.leaf 61956077040)) (.node 62183000880 (.leaf 62155613520) (.leaf 62207345200))) (.node 62737594920 (.node 62466003600 (.leaf 62388406080) (.leaf 62621198640)) (.node 62879857040 (.leaf 62758135440) (.leaf 62931588720))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 41 47 22215061440) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 63552368880 (.node 63480740400 (.node 63380837520 (.node 63337483440 (.leaf 63219808080) .empty) (.leaf 63474771360)) (.node 63513570120 (.leaf 63494170740) (.leaf 63523269810))) (.node 63811027280 (.node 63707563920 (.leaf 63623997360) (.leaf 63767254320)) (.node 64053768240 (.leaf 63910511280) (.leaf 64197025200))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 41 47 22215061440) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 63086783760 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 41 47 22215061440) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 65156050960 (.node 64864472400 (.node 64716331680 (.node 64649819520 (.leaf 64483539120) .empty) (.leaf 64816099920)) (.node 64982380320 (.leaf 64949124240) (.leaf 65148660720))) (.node 65502006570 (.node 65472907500 (.leaf 65245405680) (.leaf 65492306880)) (.node 65569904400 (.leaf 65531105640) (.leaf 65626338960))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 41 47 22215061440) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 66837330560 (.node 66345879600 (.node 66007272240 (.node 65880294480 (.leaf 65828562800) .empty) (.leaf 66079830960)) (.node 66615428880 (.leaf 66501074640) (.leaf 66647140560))) (.node 67343562000 (.node 67222275120 (.leaf 67173586480) (.leaf 67277049840)) (.node 67471043640 (.leaf 67451644260) (.leaf 67509842400))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 41 47 22215061440) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 65725099440 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 41 47 22215061440) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 64340282160 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 41 47 22215061440) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 61623516240 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 41 47 22215061440) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 55995564240 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 41 47 22215061440) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 43609806240 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 41 47 22215061440) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (41 * maximumGapScale : ℕ) 21
      (47 * (maximumGapScale / 10) : ℕ) 59096054160 =
      [0, 3658168800, 4655851200, 5986094400, 10575433440, 13568480640, 15098260320, 25407645120, 28932789600, 30396057120, 32923519200, 32923519200, 55138580640, 65780526240, 67775891040, 68108451840, 71301035520, 72830815200, 81410883840, 82408566240, 87796051200] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 41 47 59096054160 = 22215061440 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 41 47 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 41 47 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 41 47 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 41 47 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 41 47 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 41 47 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 41 47 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 41 47 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 41 47 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 41 47 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 41 47 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 41 47 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 41 47 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 41 47 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 41 47 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 41 47 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 41 47 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 41 47 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 41 47 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 41 47 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 41 47 20 phases = true := by
  decide +kernel

theorem exactSample_41_47 :
    ramseyMaxGap ((41 : ℕ) : ℝ) 21 (((47 : ℕ) : ℝ)/10) =
      ((22215061440 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 41 47 (by decide) 22215061440 59096054160 phases ?_ phasesBound witnessGap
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
