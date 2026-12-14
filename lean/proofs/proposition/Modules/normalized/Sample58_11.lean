import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 1222160940 (.node 750109360 (.node 387987600 (.node 232792560 (.leaf 166280400) .empty) (.leaf 444422160)) (.node 1090449360 (.leaf 931170240) (.leaf 1112231120))) (.node 1529779680 (.node 1396755360 (.node 1363499280 (.leaf 1293292000) .empty) (.leaf 1474352880)) (.node 1821259440 (.leaf 1629547920) (.leaf 1836474640))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 58 11 29906997120) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 3026303280 (.node 2735312580 (.node 2476066320 (.node 2444321880 (.leaf 2128389120) .empty) (.leaf 2726998560)) (.node 2893278960 (.leaf 2793510720) (.leaf 2948705760))) (.node 3420259920 (.node 3133746000 (.leaf 3075312240) (.leaf 3277002960)) (.node 3563516880 (.leaf 3534214320) (.leaf 3672949280))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 58 11 29906997120) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 2017535520 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 58 11 29906997120) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 4655851200 (.node 4190266080 (.node 4112668560 (.node 4090497840 (.leaf 4035071040) .empty) (.leaf 4121797680)) (.node 4539454920 (.leaf 4507710480) (.leaf 4642157520))) (.node 5509423920 (.node 5287716720 (.leaf 5043838800) (.leaf 5354228880)) (.node 5871545680 (.leaf 5565858480) (.leaf 6052606560))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 58 11 29906997120) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 7249825440 (.node 6942695760 (.node 6651216000 (.node 6595789200 (.leaf 6414728320) .empty) (.leaf 6750984240)) (.node 7061374320 (.leaf 6957910960) (.leaf 7138971840))) (.node 7914947040 (.node 7597502640 (.leaf 7565758200) (.leaf 7856748900)) (.node 8014715280 (.leaf 7992544560) (.leaf 8070142080))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 58 11 29906997120) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 6233667440 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 58 11 29906997120) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 3957473520 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 58 11 29906997120) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 9156507360 (.node 8655650640 (.node 8398439280 (.node 8255182320 (.leaf 8196748560) .empty) (.leaf 8541696240)) (.node 8794385600 (.leaf 8684953200) (.leaf 9078909840))) (.node 9544494960 (.node 9234104880 (.leaf 9211934160) (.leaf 9311702400)) (.node 9660891240 (.leaf 9629146800) (.leaf 9763593840))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 58 11 29906997120) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 11174042880 (.node 10575433440 (.node 10409153040 (.node 10181611440 (.leaf 10165275120) .empty) (.leaf 10475665200)) (.node 10687294800 (.leaf 10630860240) (.leaf 10992982000))) (.node 11772652320 (.node 11660790960 (.leaf 11355103760) (.leaf 11717225520)) (.node 11938932720 (.leaf 11872420560) (.leaf 12064132080))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 58 11 29906997120) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 9777287520 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 58 11 29906997120) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 13191578400 (.node 12978185220 (.node 12687194520 (.node 12584491920 (.leaf 12371261760) .empty) (.leaf 12718938960)) (.node 13113980880 (.leaf 13036383360) (.leaf 13136151600))) (.node 13806389520 (.node 13519875600 (.leaf 13269175920) (.leaf 13663132560)) (.node 13949646480 (.leaf 13915821920) (.leaf 14200346160))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 58 11 29906997120) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 15286711440 (.node 14750583120 (.node 14433138720 (.node 14355541200 (.leaf 14333370480) .empty) (.leaf 14491336860)) (.node 14885030160 (.leaf 14782327560) (.leaf 14898723840))) (.node 15696869760 (.node 15530589360 (.leaf 15303047760) (.leaf 15597101520)) (.node 15808731120 (.leaf 15752296560) (.leaf 16114418320))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 58 11 29906997120) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 14277943680 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 58 11 29906997120) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 12182810640 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 58 11 29906997120) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 8147739600 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 58 11 29906997120) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 33754921200 (.node 33590597040 (.node 33172939800 (.node 33056543520 (.leaf 32668555920) .empty) (.leaf 33204684240)) (.node 33621896880 (.leaf 33599726160) (.leaf 33677323680))) (.node 34686091440 (.node 34435391760 (.node 34292134800 (.leaf 34178180400) .empty) (.leaf 34578648720)) (.node 34819115760 (.leaf 34721905680) (.leaf 34918884000))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 58 11 29906997120) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 36082846800 (.node 35584005600 (.node 35151676560 (.node 34996481520 (.leaf 34985396160) .empty) (.leaf 35236328400)) (.node 35875920080 (.leaf 35694859200) (.leaf 35891135280))) (.node 36238041840 (.node 36199243080 (.leaf 36182615040) (.leaf 36209824560)) (.node 36348895440 (.leaf 36315639360) (.leaf 36411495120))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 58 11 29906997120) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 34977082140 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 58 11 29906997120) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 37479602160 (.node 36781224480 (.node 36600163600 (.node 36548431920 (.leaf 36490233780) .empty) (.leaf 36621945360)) (.node 37267972560 (.leaf 36962285360) (.leaf 37324407120))) (.node 38177979840 (.node 37712394720 (.leaf 37546114320) (.leaf 37789992240)) (.node 38606808240 (.leaf 38294376120) (.leaf 38712033360))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 58 11 29906997120) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 39843342000 (.node 39508223040 (.node 39299616720 (.node 38876357520 (.leaf 38798760000) .empty) (.leaf 39413571120)) (.node 39700085040 (.leaf 39556828080) (.leaf 39807527760))) (.node 40117917840 (.node 40040320320 (.leaf 39940552080) (.leaf 40106832480)) (.node 40357764720 (.leaf 40273112880) (.leaf 40635234640))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 58 11 29906997120) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 38743333200 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 58 11 29906997120) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 36419102720 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 58 11 29906997120) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 41437075680 (.node 41304051360 (.node 41178417280 (.node 40997356400 (.leaf 40816295520) .empty) (.leaf 41204283120)) (.node 41331260880 (.leaf 41320679400) (.leaf 41359478160))) (.node 41721599920 (.node 41532931440 (.leaf 41470331760) (.leaf 41611670100)) (.node 42389408880 (.leaf 41902660800) (.leaf 42601038480))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 58 11 29906997120) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 43997793840 (.node 43728244560 (.node 43299416160 (.node 42911428560 (.leaf 42833831040) .empty) (.leaf 43415812440)) (.node 43864769520 (.leaf 43833469680) (.leaf 43920196320))) (.node 44678264400 (.node 44421053040 (.leaf 44353829520) (.leaf 44629659360)) (.node 44821521360 (.leaf 44696171520) (.leaf 44928964080))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 58 11 29906997120) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 42667550640 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 58 11 29906997120) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 45826878240 (.node 45394549200 (.node 45228268800 (.node 45161756640 (.leaf 45108035280) .empty) (.leaf 45239354160)) (.node 45713107440 (.leaf 45479201040) (.leaf 45756670960))) (.node 46442115720 (.node 46118792720 (.leaf 45937731840) (.leaf 46299853600)) (.node 46480914480 (.leaf 46452697200) (.leaf 46558512000))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 58 11 29906997120) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 48032864880 (.node 47510845200 (.node 46843036240 (.node 46733106420 (.leaf 46654367760) .empty) (.leaf 47024097120)) (.node 47788986960 (.leaf 47722474800) (.leaf 47955267360))) (.node 48537248760 (.node 48420852480 (.leaf 48246258060) (.leaf 48484341360)) (.node 48986205840 (.leaf 48679510880) (.leaf 49041632640))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 58 11 29906997120) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 46591768080 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 58 11 29906997120) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 44964778320 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 58 11 29906997120) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 40705441920 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 58 11 29906997120) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 16295479200 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 58 11 29906997120) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 50086214640 (.node 49799700720 (.node 49542489360 (.node 49475265840 (.leaf 49152486240) .empty) (.leaf 49751095680)) (.node 49942957680 (.leaf 49817607840) (.leaf 50050400400))) (.node 50515985520 (.node 50349705120 (.node 50283192960 (.leaf 50229471600) .empty) (.leaf 50360790480)) (.node 50878107280 (.leaf 50834543760) (.leaf 50948314560))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 58 11 29906997120) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 51854542740 (.node 51602350800 (.node 51563552040 (.node 51421289920 (.leaf 51240229040) .empty) (.leaf 51574133520)) (.node 51713204400 (.leaf 51679948320) (.leaf 51775804080))) (.node 52296163920 (.node 52067935920 (.leaf 51964472560) (.leaf 52145533440)) (.node 52819406640 (.leaf 52632281520) (.leaf 52843911120))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 58 11 29906997120) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 51059168160 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 58 11 29906997120) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 54163068960 (.node 53605777680 (.node 53367694380 (.node 53076703680 (.leaf 52999106160) .empty) (.leaf 53542288800)) (.node 53800947200 (.leaf 53658685080) (.leaf 54107642160))) (.node 54663925680 (.node 54273922560 (.leaf 54240666480) (.leaf 54596702160)) (.node 54939044160 (.leaf 54872532000) (.leaf 55064394000))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 58 11 29906997120) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 56180604480 (.node 55482226800 (.node 55404629280 (.node 55350907920 (.leaf 55207650960) .empty) (.leaf 55471141440)) (.node 55637421840 (.leaf 55494164880) (.leaf 55999543600))) (.node 56723787120 (.node 56684988360 (.leaf 56361665360) (.leaf 56695569840)) (.node 56834640720 (.leaf 56801384640) (.leaf 57189372240))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 58 11 29906997120) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 55171836720 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 58 11 29906997120) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 52910423280 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 58 11 29906997120) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 58663725120 (.node 58031859600 (.node 57940842960 (.node 57753717840 (.leaf 57417600240) .empty) (.leaf 57965347440)) (.node 58198140000 (.leaf 58120542480) (.leaf 58489130700))) (.node 58922383520 (.node 58780121400 (.leaf 58727214000) (.leaf 58796749440)) (.node 59284505280 (.leaf 59229078480) (.leaf 59362102800))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 58 11 29906997120) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 60329087280 (.node 60060480480 (.node 59925705840 (.node 59785362000 (.leaf 59718138480) .empty) (.leaf 59993968320)) (.node 60238498320 (.leaf 60185830320) (.leaf 60293273040))) (.node 60615601200 (.node 60592577760 (.leaf 60472344240) (.leaf 60603663120)) (.node 61120979920 (.leaf 60758858160) (.leaf 61302040800))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 58 11 29906997120) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 59395358880 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 58 11 29906997120) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 62539036560 (.node 61956077040 (.node 61845223440 (.node 61817006160 (.leaf 61806424680) .empty) (.leaf 61922820960)) (.node 62310808560 (.leaf 62000418480) (.leaf 62388406080))) (.node 63319576320 (.node 63153295920 (.leaf 63086783760) (.leaf 63241978800)) (.node 63610567020 (.leaf 63552368880) (.leaf 63681698080))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 58 11 29906997120) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 65115404640 (.node 64483539120 (.node 63918185760 (.node 63901557720 (.leaf 63848650320) .empty) (.leaf 64405941600)) (.node 64906798320 (.leaf 64516795200) (.leaf 65047142160))) (.node 65414709360 (.node 65181916800 (.leaf 65123718660) (.leaf 65359934640)) (.node 65593780560 (.leaf 65450523600) (.leaf 65737037520))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 58 11 29906997120) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 63785161440 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 58 11 29906997120) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 61483101680 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 58 11 29906997120) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 57266969760 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 58 11 29906997120) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 67077513360 (.node 66938442480 (.node 66604538000 (.node 66423477120 (.leaf 66242416240) .empty) (.leaf 66927861000)) (.node 67032005040 (.leaf 66966659760) (.leaf 67044257280))) (.node 68208220080 (.node 67660472880 (.node 67432244880 (.leaf 67121854800) .empty) (.leaf 68180832720)) (.node 68363415120 (.leaf 68274732240) (.leaf 68441012640))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 58 11 29906997120) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 69954164280 (.node 69527377920 (.node 68970086640 (.node 68906597760 (.leaf 68803134400) .empty) (.leaf 69039622080)) (.node 69638231520 (.leaf 69604975440) (.leaf 69804511920))) (.node 70303353120 (.node 70236840960 (.leaf 70028234640) (.leaf 70245154980)) (.node 70481370960 (.leaf 70458548160) (.leaf 70536145680))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 58 11 29906997120) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 68732003340 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 58 11 29906997120) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 71725974320 (.node 71182791680 (.node 70858473840 (.node 70715216880 (.leaf 70639609040) .empty) (.leaf 71001730800)) (.node 71544913440 (.leaf 71363852560) (.leaf 71700108480))) (.node 72153441360 (.node 72059878800 (.leaf 72049297320) (.leaf 72088096080)) (.node 72198949680 (.leaf 72165693600) (.leaf 72243291120))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 58 11 29906997120) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 74138304240 (.node 73484851440 (.node 73302269040 (.node 73033374960 (.leaf 72553681200) .empty) (.leaf 73396168560)) (.node 73924570720 (.leaf 73562448960) (.leaf 74091522960))) (.node 74726411760 (.node 74571216720 (.leaf 74161058400) (.leaf 74648814240)) (.node 74925948240 (.leaf 74759667840) (.leaf 75075600600))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 58 11 29906997120) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 72398486160 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 58 11 29906997120) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 70571959920 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 58 11 29906997120) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 76266424080 (.node 75761045360 (.node 75602807280 (.node 75579984480 (.leaf 75424789440) .empty) (.leaf 75657582000)) (.node 75979910160 (.leaf 75836653200) (.leaf 76123167120))) (.node 76666349760 (.node 76485288880 (.leaf 76304228000) (.leaf 76588752240)) (.node 76847410640 (.leaf 76821544800) (.leaf 77054337360))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 58 11 29906997120) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 78154811280 (.node 77364727440 (.node 77287129920 (.node 77209532400 (.leaf 77181315120) .empty) (.leaf 77320386000)) (.node 77675117520 (.leaf 77519922480) (.leaf 78085275840))) (.node 78683885280 (.node 78517604880 (.leaf 78423705360) (.leaf 78606287760)) (.node 79259740560 (.leaf 79212959280) (.leaf 79282494720))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 58 11 29906997120) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 77170733640 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 58 11 29906997120) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 80779018320 (.node 80197036920 (.node 80003043120 (.node 79881104160 (.leaf 79847848080) .empty) (.leaf 80047384560)) (.node 80546225760 (.leaf 80488027620) (.leaf 80701420800))) (.node 81244603440 (.node 80958089520 (.leaf 80882481680) (.leaf 81101346480)) (.node 81425664320 (.leaf 81387860400) (.leaf 81606725200))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 58 11 29906997120) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 82441822320 (.node 82292169960 (.node 81968846960 (.node 81942981120 (.leaf 81787786080) .empty) (.leaf 82001179260)) (.node 82330968720 (.leaf 82302751440) (.leaf 82408566240))) (.node 83206712160 (.node 82641358800 (.leaf 82486163760) (.leaf 82796553840)) (.node 83545141680 (.leaf 83276247600) (.leaf 83805321600))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 58 11 29906997120) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 81710188560 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 58 11 29906997120) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 79692653040 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 58 11 29906997120) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 75366591300 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 58 11 29906997120) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 65880294480 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 58 11 29906997120) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 49119230160 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 58 11 29906997120) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (58 * maximumGapScale : ℕ) 21
      (11 * (maximumGapScale / 10) : ℕ) 78423705360 =
      [0, 657296640, 2738736000, 11721790080, 15884668800, 18842503680, 20403583200, 31906274400, 32946994080, 39848608800, 40368968640, 42669506880, 50392742400, 54035261280, 54035261280, 83942258400, 87064417440, 102949086240, 107632324800, 112370338080, 114972137280] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 58 11 78423705360 = 29906997120 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 58 11 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 58 11 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 58 11 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 58 11 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 58 11 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 58 11 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 58 11 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 58 11 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 58 11 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 58 11 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 58 11 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 58 11 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 58 11 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 58 11 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 58 11 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 58 11 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 58 11 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 58 11 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 58 11 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 58 11 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 58 11 20 phases = true := by
  decide +kernel

theorem exactSample_58_11 :
    ramseyMaxGap ((58 : ℕ) : ℝ) 21 (((11 : ℕ) : ℝ)/10) =
      ((29906997120 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 58 11 (by decide) 29906997120 78423705360 phases ?_ phasesBound witnessGap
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
