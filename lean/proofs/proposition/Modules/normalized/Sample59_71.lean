import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 1319157840 (.node 756575820 (.node 314954640 (.node 196978320 (.leaf 77597520) .empty) (.leaf 432329040)) (.node 964426320 (.leaf 853572720) (.leaf 1054413360))) (.node 1658646990 (.node 1557919440 (.node 1370889520 (.leaf 1357956600) .empty) (.leaf 1629547920)) (.node 1798851600 (.leaf 1793872080) (.leaf 1928852640))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 59 71 31260715200) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 2993047200 (.node 2638315680 (.node 2518392240 (.node 2095133040 (.leaf 2036934900) .empty) (.leaf 2560718160)) (.node 2918860560 (.leaf 2871108240) (.leaf 2939006070))) (.node 3854010160 (.node 3317293980 (.leaf 3237932880) (.leaf 3841077240)) (.node 3918674760 (.leaf 3905741840) (.leaf 3957473520))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 59 71 31260715200) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 2028620880 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 59 71 31260715200) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 5121436320 (.node 4423058640 (.node 4219365150 (.node 4190266080 (.leaf 4057241760) .empty) (.leaf 4279801680)) (.node 4888643760 (.leaf 4655851200) (.leaf 5021668080))) (.node 5499724230 (.node 5199033840 (.leaf 5173168000) (.leaf 5481206640)) (.node 5640742800 (.leaf 5553765360) (.leaf 5936210280))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 59 71 31260715200) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 7001683920 (.node 6492325840 (.node 6440594160 (.node 6401795400 (.leaf 6200747280) .empty) (.leaf 6479392920)) (.node 6780083310 (.leaf 6617959920) (.leaf 6920287920))) (.node 7639828560 (.node 7150057200 (.leaf 7118551440) (.leaf 7216569360)) (.node 7682154480 (.leaf 7654767120) (.leaf 7708020320))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 59 71 31260715200) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 6085862640 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 59 71 31260715200) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 4030986960 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 59 71 31260715200) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 9027178160 (.node 8458129680 (.node 8214251760 (.node 8040296880 (.leaf 7992544560) .empty) (.leaf 8394225840)) (.node 8962513560 (.leaf 8923714800) (.leaf 8975446480))) (.node 9777287520 (.node 9401238000 (.node 9178678080 (.leaf 9133684560) .empty) (.leaf 9544494960)) (.node 9883102320 (.leaf 9873143280) (.leaf 10010080080))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 59 71 31260715200) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 11510298800 (.node 10762179120 (.node 10475665200 (.node 10320470160 (.leaf 10268738480) .empty) (.leaf 10602642960)) (.node 11259808560 (.leaf 11207298960) (.leaf 11322183600))) (.node 12027615600 (.node 11562030480 (.leaf 11523231720) (.leaf 11739396240)) (.node 12271493520 (.leaf 12123120240) (.leaf 12338005680))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 59 71 31260715200) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 10242872640 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 59 71 31260715200) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 26538351840 (.node 26072766720 (.node 25839974160 (.node 25717451760 (.leaf 25706949840) .empty) (.leaf 26031685680)) (.node 26239047120 (.leaf 26130964860) (.leaf 26305559280))) (.node 27003936960 (.node 26809943160 (.leaf 26771144400) (.leaf 26822876080)) (.node 27411323940 (.leaf 27236729520) (.leaf 27490685040))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 59 71 31260715200) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 28805016240 (.node 28210225680 (.node 28090302240 (.node 28064436400 (.leaf 28012704720) .empty) (.leaf 28132085520)) (.node 28691683020 (.leaf 28323094800) (.leaf 28799765280))) (.node 29357728400 (.node 29170698480 (.leaf 29099070000) (.leaf 29305996720)) (.node 29409460080 (.leaf 29370661320) (.leaf 29564655120))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 59 71 31260715200) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 27835338960 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 59 71 31260715200) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 12803590800 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 59 71 31260715200) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 7759752000 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 59 71 31260715200) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 31173040080 (.node 30573422880 (.node 30453499440 (.node 30340630320 (.leaf 29972042100) .empty) (.leaf 30531639600)) (.node 30651020400 (.leaf 30599288720) (.leaf 30828386160))) (.node 31840849040 (.node 31426995600 (.node 31360483440 (.leaf 31252401180) .empty) (.leaf 31659788160)) (.node 31892580720 (.leaf 31853781960) (.leaf 32125373280))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 59 71 31260715200) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 33211738560 (.node 32946273360 (.node 32612121360 (.node 32532760260 (.leaf 32424678000) .empty) (.leaf 32632039440)) (.node 33134141040 (.leaf 32956775280) (.leaf 33160006880))) (.node 33488872560 (.node 33371498160 (.leaf 33253521840) (.leaf 33405732360)) (.node 33910116240 (.leaf 33813119340) (.leaf 34020969840))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 59 71 31260715200) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 32358165840 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 59 71 31260715200) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 35151676560 (.node 34686091440 (.node 34427433040 (.node 34414500120 (.leaf 34375701360) .empty) (.leaf 34614462960)) (.node 34985396160 (.leaf 34855395120) (.leaf 35093478420))) (.node 35694859200 (.node 35574935760 (.leaf 35462066640) (.leaf 35617261680)) (.node 35975404080 (.leaf 35927651760) (.leaf 35995549590))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 59 71 31260715200) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 37275908670 (.node 36962285360 (.node 36373837500 (.node 36294476400 (.leaf 36049590720) .empty) (.leaf 36897620760)) (.node 37014017040 (.leaf 36975218280) (.leaf 37246809600))) (.node 37712394720 (.node 37479602160 (.leaf 37336345200) (.leaf 37654196580)) (.node 38078211600 (.leaf 37945187280) (.leaf 38177979840))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 59 71 31260715200) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 36033837840 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 59 71 31260715200) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 34110956880 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 59 71 31260715200) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 39535936440 (.node 39142406160 (.node 38610308880 (.node 38556267750 (.leaf 38255577360) .empty) (.leaf 38697286320)) (.node 39458338920 (.leaf 39257290800) (.leaf 39497137680))) (.node 39807527760 (.node 39674503440 (.leaf 39548869360) (.leaf 39735899280)) (.node 39971851920 (.leaf 39836626830) (.leaf 39976831440))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 59 71 31260715200) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 41096840400 (.node 40738698000 (.node 40696372080 (.node 40273112880 (.leaf 40206600720) .empty) (.leaf 40711310640)) (.node 40816295520 (.leaf 40790429680) (.leaf 41049088080))) (.node 41450769360 (.node 41171027040 (.leaf 41116985910) (.leaf 41270795280)) (.node 42019057080 (.leaf 41980258320) (.leaf 42031990000))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 59 71 31260715200) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 40175094960 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 59 71 31260715200) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 43199647920 (.node 42601038480 (.node 42235221600 (.node 42190228080 (.leaf 42135453360) .empty) (.leaf 42457781520)) (.node 42939645840 (.leaf 42833831040) (.leaf 43066623600))) (.node 43377013680 (.node 43299416160 (.leaf 43262659440) (.leaf 43325282000)) (.node 43659186480 (.leaf 43532208720) (.leaf 43818722640))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 59 71 31260715200) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 45328037040 (.node 44795939760 (.node 44579775240 (.node 44566842320 (.leaf 44378727120) .empty) (.leaf 44618574000)) (.node 45098267760 (.leaf 45084159120) (.leaf 45179663760))) (.node 46540604880 (.node 45860134320 (.leaf 45394549200) (.leaf 46392231600)) (.node 47101694640 (.leaf 46636109520) (.leaf 47140493400))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 59 71 31260715200) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 44263842480 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 59 71 31260715200) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 42083721680 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 59 71 31260715200) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 38229711520 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 59 71 31260715200) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 29863959840 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 59 71 31260715200) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 48653645040 (.node 48051123120 (.node 47456426160 (.node 47403916560 (.leaf 47341541520) .empty) (.leaf 47901546000)) (.node 48188059920 (.leaf 48061082160) (.leaf 48420852480))) (.node 49262487120 (.node 48886437600 (.node 48790581840 (.leaf 48780622800) .empty) (.leaf 49119230160)) (.node 49530040560 (.leaf 49485047040) (.leaf 49636546960))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 59 71 31260715200) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 50955704800 (.node 50301100080 (.node 50205595440 (.node 49740010320 (.leaf 49701211560) .empty) (.leaf 50269499280)) (.node 50491481040 (.leaf 50449473360) (.leaf 50903973120))) (.node 51662041200 (.node 51447155760 (.leaf 50981570640) (.leaf 51513667920)) (.node 52045765200 (.leaf 51743437200) (.leaf 52223130960))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 59 71 31260715200) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 49688278640 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 59 71 31260715200) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 53464691280 (.node 53109959760 (.node 52577862480 (.node 52462977840 (.leaf 52274862640) .empty) (.leaf 53022982320)) (.node 53182518480 (.leaf 53164000890) (.leaf 53309496240))) (.node 53775081360 (.node 53542288800 (.leaf 53490557120) (.leaf 53642057040)) (.node 54240666480 (.leaf 54007873920) (.leaf 54383923440))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 59 71 31260715200) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 55425792240 (.node 54745050360 (.node 54632738160 (.node 54606483360 (.leaf 54473459040) .empty) (.leaf 54706251600)) (.node 54809714960 (.leaf 54757983280) (.leaf 54822647880))) (.node 55792616880 (.node 55724719050 (.leaf 55670677920) (.leaf 55744864560)) (.node 56051275280 (.leaf 56025409440) (.leaf 56103006960))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 59 71 31260715200) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 54444359970 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 59 71 31260715200) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 52261929720 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 59 71 31260715200) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 57105805680 (.node 56864873520 (.node 56626790220 (.node 56568592080 (.leaf 56145332880) .empty) (.leaf 56635104240)) (.node 57005078130 (.leaf 56869853040) (.leaf 57034177200))) (.node 57584414160 (.node 57344567280 (.node 57305768520 (.leaf 57292835600) .empty) (.leaf 57383366040)) (.node 57699298800 (.leaf 57609311760) (.leaf 57720302640))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 59 71 31260715200) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 58896517680 (.node 58466746800 (.node 58285437210 (.node 58231396080 (.leaf 57907149300) .empty) (.leaf 58348770480)) (.node 58663725120 (.leaf 58586127600) (.leaf 58763493360))) (.node 59362102800 (.node 59187508380 (.leaf 59129310240) (.leaf 59295590640)) (.node 59827687920 (.leaf 59594895360) (.leaf 59866486680))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 59 71 31260715200) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 57810152400 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 59 71 31260715200) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 61146845760 (.node 60875254440 (.node 60792114240 (.node 60547228560 (.leaf 60467867460) .empty) (.leaf 60866300880)) (.node 61069248240 (.leaf 60891882480) (.leaf 61120979920))) (.node 61856308800 (.node 61379638320 (.leaf 61266769200) (.leaf 61748226540)) (.node 62155613520 (.leaf 61861559760) (.leaf 62227242000))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 59 71 31260715200) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 63397173840 (.node 62820735120 (.node 62466003600 (.node 62427204840 (.leaf 62414271920) .empty) (.leaf 62621198640)) (.node 62931588720 (.leaf 62920503360) (.leaf 63028585620))) (.node 63707563920 (.node 63629966400 (.leaf 63588183120) (.leaf 63681698080)) (.node 64209665520 (.leaf 63884929680) (.leaf 64229583600))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 59 71 31260715200) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 62362540240 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 59 71 31260715200) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 59879419600 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 59 71 31260715200) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 56130394320 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 59 71 31260715200) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 65481221520 (.node 64910325480 (.node 64716331680 (.node 64483539120 (.leaf 64417026960) .empty) (.leaf 64897392560)) (.node 65181916800 (.leaf 64949124240) (.leaf 65414709360))) (.node 66190684560 (.node 65688582960 (.node 65668664880 (.leaf 65589303780) .empty) (.leaf 66013318800)) (.node 66268282080 (.leaf 66216550400) (.leaf 66310065360))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 59 71 31260715200) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 67671006480 (.node 67432244880 (.node 67077513360 (.node 66966659760 (.leaf 66869662860) .empty) (.leaf 67277049840)) (.node 67483976560 (.leaf 67471043640) (.leaf 67535708240))) (.node 68150021940 (.node 67911938640 (.leaf 67742634960) (.leaf 68041939680)) (.node 68518610160 (.leaf 68208220080) (.leaf 68631479280))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 59 71 31260715200) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 66428041680 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 59 71 31260715200) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 70303353120 (.node 69430381020 (.node 69106134240 (.node 69090381360 (.leaf 69031947600) .empty) (.leaf 69351019920)) (.node 70031761800 (.leaf 70018828880) (.leaf 70070560560))) (.node 70602657840 (.node 70392888720 (.leaf 70332452190) (.leaf 70536145680)) (.node 70768938240 (.leaf 70710740100) (.leaf 71001730800))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 59 71 31260715200) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 72198949680 (.node 71666852400 (.node 71431501680 (.node 71312120880 (.leaf 71234523360) .empty) (.leaf 71612811270)) (.node 72088096080 (.leaf 71991099180) (.leaf 72177945840))) (.node 72553681200 (.node 72313834320 (.leaf 72288936720) (.leaf 72514882440)) (.node 72605412880 (.leaf 72592479960) (.leaf 72731046960))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 59 71 31260715200) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 71134755120 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 59 71 31260715200) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 68751402720 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 59 71 31260715200) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 73795241520 (.node 73263144240 (.node 73028395440 (.node 72893170350 (.leaf 72864071280) .empty) (.leaf 73033374960)) (.node 73752915600 (.leaf 73329656400) (.leaf 73767854160))) (.node 74153383920 (.node 73872839040 (.leaf 73846973200) (.leaf 74105631600)) (.node 74227570560 (.leaf 74173529430) (.leaf 74507312880))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 59 71 31260715200) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 75657582000 (.node 75191996880 (.node 75140265200 (.node 75088533520 (.leaf 75075600600) .empty) (.leaf 75153198120)) (.node 75453888510 (.leaf 75291765120) (.leaf 75514325040))) (.node 76319202960 (.node 76123167120 (.leaf 75890374560) (.leaf 76256191440)) (.node 76381825520 (.leaf 76355959680) (.leaf 76433557200))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 59 71 31260715200) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 74610015480 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 59 71 31260715200) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 78154811280 (.node 77623385840 (.node 77320386000 (.node 76875266160 (.leaf 76715730000) .empty) (.leaf 77435270640)) (.node 77675117520 (.leaf 77636318760) (.leaf 77852483280))) (.node 78916677840 (.node 78384580560 (.leaf 78236207280) (.leaf 78451092720)) (.node 78994275360 (.leaf 78942543680) (.leaf 79406767440))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 59 71 31260715200) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 80512969680 (.node 80209969840 (.node 80158238160 (.node 79692653040 (.leaf 79597148400) .empty) (.leaf 80197036920)) (.node 80398085040 (.leaf 80368207920) (.leaf 80413201440))) (.node 81107666640 (.node 80958089520 (.leaf 80779018320) (.leaf 81011810880)) (.node 81244603440 (.leaf 81117625680) (.leaf 81477396000))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 59 71 31260715200) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 79448775120 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 59 71 31260715200) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 76588752240 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 59 71 31260715200) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 72792442800 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 59 71 31260715200) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 64308944700 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 59 71 31260715200) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 47153426320 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 59 71 31260715200) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (59 * maximumGapScale : ℕ) 21
      (71 * (maximumGapScale / 10) : ℕ) 5553765360 =
      [0, 7648898400, 18822941280, 25540669440, 38776589280, 43565464800, 58397676480, 60126992640, 73429424640, 75025716480, 77154105600, 108414820800, 108414820800, 109279478880, 112671599040, 115265573280, 116396280000, 122049813600, 125375421600, 133888978080, 136549464480] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 59 71 5553765360 = 31260715200 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 59 71 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 59 71 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 59 71 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 59 71 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 59 71 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 59 71 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 59 71 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 59 71 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 59 71 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 59 71 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 59 71 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 59 71 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 59 71 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 59 71 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 59 71 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 59 71 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 59 71 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 59 71 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 59 71 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 59 71 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 59 71 20 phases = true := by
  decide +kernel

theorem exactSample_59_71 :
    ramseyMaxGap ((59 : ℕ) : ℝ) 21 (((71 : ℕ) : ℝ)/10) =
      ((31260715200 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 59 71 (by decide) 31260715200 5553765360 phases ?_ phasesBound witnessGap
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
