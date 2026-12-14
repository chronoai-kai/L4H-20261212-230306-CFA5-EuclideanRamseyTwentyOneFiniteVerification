import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 698377680 (.node 387987600 (.node 232792560 (.node 166280400 (.leaf 150630480) .empty) (.leaf 320089770)) (.node 444422160 (.leaf 426786360) (.leaf 670990320))) (.node 1090449360 (.node 853572720 (.node 764889840 (.leaf 750109360) .empty) (.leaf 931170240)) (.node 1163962800 (.leaf 1112231120) (.leaf 1222160940))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 29 11 16295479200) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 1629547920 (.node 1460244240 (.node 1396755360 (.node 1363499280 (.leaf 1293292000) .empty) (.leaf 1435554120)) (.node 1513151640 (.leaf 1474352880) (.leaf 1529779680))) (.node 1836474640 (.node 1829084400 (.leaf 1821259440) (.leaf 1833241410)) (.node 2017535520 (.leaf 1939938000) (.leaf 2095133040))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 29 11 16295479200) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1230474960 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 29 11 16295479200) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 2735312580 (.node 2518392240 (.node 2444321880 (.node 2427693840 (.leaf 2294669520) .empty) (.leaf 2476066320)) (.node 2664181520 (.leaf 2560718160) (.leaf 2726998560))) (.node 2971528560 (.node 2893278960 (.leaf 2793510720) (.leaf 2948705760)) (.node 3062117520 (.leaf 3026303280) (.leaf 3075312240))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 29 11 16295479200) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 3563516880 (.node 3420259920 (.node 3277002960 (.node 3205374480 (.leaf 3133746000) .empty) (.leaf 3348631440)) (.node 3530687160 (.leaf 3491888400) (.leaf 3534214320))) (.node 3957473520 (.node 3672949280 (.leaf 3637383750) (.leaf 3854010160)) (.node 4090497840 (.leaf 4035071040) (.leaf 4112668560))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 29 11 16295479200) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 3129766640 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 29 11 16295479200) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 2128389120 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 29 11 16295479200) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 4642157520 (.node 4507710480 (.node 4248464220 (.node 4216131920 (.leaf 4190266080) .empty) (.leaf 4423058640)) (.node 4550036400 (.leaf 4539454920) (.leaf 4578253680))) (.node 4733448720 (.node 4655851200 (.leaf 4643598960) (.leaf 4689107280)) (.node 4888643760 (.leaf 4830445620) (.leaf 5043838800))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 29 11 16295479200) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 5871545680 (.node 5548222680 (.node 5509423920 (.node 5441526090 (.leaf 5354228880) .empty) (.leaf 5523532560)) (.node 5753301840 (.leaf 5565858480) (.leaf 5792426640))) (.node 6169002840 (.node 5975009040 (.leaf 5886326160) (.leaf 6052606560)) (.node 6285399120 (.leaf 6233667440) (.leaf 6343597260))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 29 11 16295479200) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 5287716720 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 29 11 16295479200) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 6942695760 (.node 6628461840 (.node 6581680560 (.node 6556990440 (.leaf 6414728320) .empty) (.leaf 6595789200)) (.node 6651216000 (.leaf 6634587960) (.leaf 6750984240))) (.node 7061374320 (.node 6954677730 (.leaf 6950520720) (.leaf 6957910960)) (.node 7216569360 (.leaf 7138971840) (.leaf 7249825440))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 29 11 16295479200) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 8014715280 (.node 7682154480 (.node 7565758200 (.node 7549130160 (.leaf 7423496080) .empty) (.leaf 7597502640)) (.node 7914947040 (.leaf 7856748900) (.leaf 7992544560))) (.node 8196748560 (.node 8092964880 (.leaf 8070142080) (.leaf 8147739600)) (.node 8255182320 (.leaf 8251202960) (.leaf 8326810800))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 29 11 16295479200) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 7416105840 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 29 11 16295479200) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 6351911280 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 29 11 16295479200) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 4121797680 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 29 11 16295479200) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 8794385600 (.node 8655650640 (.node 8613324720 (.node 8541696240 (.leaf 8470067760) .empty) (.leaf 8652123480)) (.node 8756581680 (.leaf 8684953200) (.leaf 8758820070))) (.node 9211934160 (.node 9078909840 (.leaf 8975446480) (.leaf 9156507360)) (.node 9311702400 (.leaf 9234104880) (.leaf 9337568240))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 29 11 16295479200) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 9854885040 (.node 9699690000 (.node 9660891240 (.node 9629146800 (.leaf 9544494960) .empty) (.leaf 9671472720)) (.node 9777287520 (.leaf 9763593840) (.leaf 9810543600))) (.node 10271971710 (.node 10165275120 (.leaf 10010080080) (.leaf 10181611440)) (.node 10475665200 (.leaf 10409153040) (.leaf 10575433440))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 29 11 16295479200) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 9369900540 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 29 11 16295479200) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 11007762480 (.node 10883052180 (.node 10687294800 (.node 10669659000 (.leaf 10644968880) .empty) (.leaf 10874738160)) (.node 10941250320 (.leaf 10913862960) (.leaf 10992982000))) (.node 11406835440 (.node 11174042880 (.leaf 11096445360) (.leaf 11355103760)) (.node 11473347600 (.leaf 11465033580) (.leaf 11660790960))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 29 11 16295479200) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 12076114050 (.node 11872420560 (.node 11749898160 (.node 11717225520 (.leaf 11703116880) .empty) (.leaf 11772652320)) (.node 12064132080 (.leaf 11938932720) (.leaf 12071957040))) (.node 12493200720 (.node 12338005680 (.leaf 12182810640) (.leaf 12371261760)) (.node 12544932400 (.leaf 12537542160) (.leaf 12584491920))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 29 11 16295479200) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 11678426760 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 29 11 16295479200) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 10630860240 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 29 11 16295479200) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 13269175920 (.node 13036383360 (.node 12919987080 (.node 12803590800 (.leaf 12718938960) .empty) (.leaf 12978185220)) (.node 13136151600 (.leaf 13113980880) (.leaf 13191578400))) (.node 13591504080 (.node 13448247120 (.leaf 13372639280) (.leaf 13519875600)) (.node 13734761040 (.leaf 13663132560) (.leaf 13806389520))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 29 11 16295479200) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 14433138720 (.node 14200346160 (.node 13949646480 (.node 13915821920 (.leaf 13880256390) .empty) (.leaf 14096882800)) (.node 14333370480 (.leaf 14277943680) (.leaf 14355541200))) (.node 14750583120 (.node 14491336860 (.leaf 14459004560) (.leaf 14665931280)) (.node 14792909040 (.leaf 14782327560) (.leaf 14821126320))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 29 11 16295479200) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 13878018000 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 29 11 16295479200) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 15397565040 (.node 15131516400 (.node 14931979920 (.node 14924589680 (.leaf 14898723840) .empty) (.leaf 14976321360)) (.node 15303047760 (.leaf 15286711440) (.leaf 15393408030))) (.node 15752296560 (.node 15597101520 (.leaf 15530589360) (.leaf 15696869760)) (.node 15791095320 (.leaf 15766405200) (.leaf 15808731120))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 29 11 16295479200) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 33023287440 (.node 16295479200 (.node 16062686640 (.node 16035299280 (.leaf 16004488500) .empty) (.leaf 16114418320)) (.node 32881949100 (.leaf 32668555920) (.leaf 32978946000))) (.node 33162358320 (.node 33068795760 (.leaf 33056543520) (.leaf 33134141040)) (.node 33204684240 (.leaf 33172939800) (.leaf 33289336080))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 29 11 16295479200) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 15996174480 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 29 11 16295479200) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 14885030160 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 29 11 16295479200) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 12687194520 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 29 11 16295479200) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 8398439280 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 29 11 16295479200) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 34178180400 (.node 33677323680 (.node 33599726160 (.node 33590597040 (.leaf 33496262800) .empty) (.leaf 33621896880)) (.node 33858384560 (.leaf 33754921200) (.leaf 34075010970))) (.node 34435391760 (.node 34292134800 (.node 34220506320 (.leaf 34181707560) .empty) (.leaf 34363763280)) (.node 34578648720 (.leaf 34507020240) (.leaf 34650277200))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 29 11 16295479200) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 35053658640 (.node 34977082140 (.node 34819115760 (.node 34740866160 (.leaf 34721905680) .empty) (.leaf 34918884000)) (.node 34996481520 (.leaf 34985396160) (.leaf 35048213200))) (.node 35236328400 (.node 35190475320 (.leaf 35151676560) (.leaf 35194002480)) (.node 35284700880 (.leaf 35268072840) (.leaf 35584005600))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 29 11 16295479200) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 34686091440 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 29 11 16295479200) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 36199243080 (.node 35883310320 (.node 35772456720 (.node 35694859200 (.leaf 35617261680) .empty) (.leaf 35875920080)) (.node 36082846800 (.leaf 35891135280) (.leaf 36182615040))) (.node 36315639360 (.node 36238041840 (.leaf 36209824560) (.leaf 36252150480)) (.node 36411495120 (.leaf 36348895440) (.leaf 36419102720))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 29 11 16295479200) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 36962285360 (.node 36703626960 (.node 36600163600 (.node 36548431920 (.leaf 36490233780) .empty) (.leaf 36621945360)) (.node 36858822000 (.leaf 36781224480) (.leaf 36947504880))) (.node 37324407120 (.node 37267972560 (.leaf 37014017040) (.leaf 37285608360)) (.node 37427870480 (.leaf 37392304950) (.leaf 37479602160))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 29 11 16295479200) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 36481919760 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 29 11 16295479200) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 35588162610 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 29 11 16295479200) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 38255577360 (.node 38003385420 (.node 37789992240 (.node 37712394720 (.leaf 37561764240) .empty) (.leaf 37945187280)) (.node 38144723760 (.leaf 38100382320) (.leaf 38177979840))) (.node 38585366820 (.node 38294376120 (.leaf 38283794640) (.leaf 38410772400)) (.node 38617699120 (.leaf 38606808240) (.leaf 38712033360))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 29 11 16295479200) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 39485199600 (.node 39299616720 (.node 38979820880 (.node 38876357520 (.leaf 38798760000) .empty) (.leaf 39196447290)) (.node 39341942640 (.leaf 39303143880) (.leaf 39413571120))) (.node 39628456560 (.node 39508223040 (.leaf 39497137680) (.leaf 39556828080)) (.node 39771713520 (.leaf 39700085040) (.leaf 39807527760))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 29 11 16295479200) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 38743333200 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 29 11 16295479200) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 40169649520 (.node 40040320320 (.node 39923924040 (.node 39914970480 (.leaf 39862302480) .empty) (.leaf 39940552080)) (.node 40106832480 (.leaf 40098518460) (.leaf 40117917840))) (.node 40315438800 (.node 40273112880 (.leaf 40175094960) (.leaf 40311911640)) (.node 40382662320 (.leaf 40357764720) (.leaf 40389509160))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 29 11 16295479200) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 41004746640 (.node 40816295520 (.node 40709598930 (.node 40705441920 (.leaf 40635234640) .empty) (.leaf 40738698000)) (.node 40893893040 (.leaf 40871722320) (.leaf 40997356400))) (.node 41320679400 (.node 41204283120 (.leaf 41178417280) (.leaf 41304051360)) (.node 41359478160 (.leaf 41331260880) (.leaf 41373586800))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 29 11 16295479200) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 40406137200 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 29 11 16295479200) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 39843342000 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 29 11 16295479200) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 37546114320 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 29 11 16295479200) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 42068941200 (.node 41721599920 (.node 41611670100 (.node 41532931440 (.leaf 41470331760) .empty) (.leaf 41669868240)) (.node 41902660800 (.leaf 41825063280) (.leaf 41980258320))) (.node 42389408880 (.node 42159957840 (.leaf 42135453360) (.leaf 42347082960)) (.node 42513741270 (.leaf 42407044680) (.leaf 42549306800))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 29 11 16295479200) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 43377013680 (.node 43066623600 (.node 42833831040 (.node 42683200560 (.leaf 42667550640) .empty) (.leaf 42911428560)) (.node 43266160080 (.leaf 43124821740) (.leaf 43299416160))) (.node 43728244560 (.node 43415812440 (.leaf 43405230960) (.leaf 43532208720)) (.node 43833469680 (.leaf 43739135440) (.leaf 43864769520))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 29 11 16295479200) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 42601038480 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 29 11 16295479200) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 44606635920 (.node 44353829520 (.node 44101257200 (.node 44026892910 (.leaf 43997793840) .empty) (.leaf 44330354640)) (.node 44424580200 (.leaf 44421053040) (.leaf 44463378960))) (.node 44678264400 (.node 44629659360 (.leaf 44618574000) (.leaf 44637973380)) (.node 44749892880 (.leaf 44696171520) (.leaf 44821521360))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 29 11 16295479200) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 45394549200 (.node 45161756640 (.node 45036406800 (.node 44964778320 (.leaf 44928964080) .empty) (.leaf 45108035280)) (.node 45228268800 (.leaf 45219954780) (.leaf 45239354160))) (.node 45504098640 (.node 45436875120 (.leaf 45433347960) (.leaf 45479201040)) (.node 45713107440 (.leaf 45527573520) (.leaf 45756670960))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 29 11 16295479200) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 44893149840 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 29 11 16295479200) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 43920196320 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 29 11 16295479200) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 46452697200 (.node 46118792720 (.node 45937731840 (.node 45860134320 (.leaf 45831035250) .empty) (.leaf 45993158640)) (.node 46299853600 (.leaf 46126182960) (.leaf 46442115720))) (.node 46591768080 (.node 46495023120 (.leaf 46480914480) (.leaf 46558512000)) (.node 46674908280 (.leaf 46654367760) (.leaf 46733106420))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 29 11 16295479200) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 47510845200 (.node 47190377520 (.node 47024097120 (.node 46946499600 (.leaf 46843036240) .empty) (.leaf 47101694640)) (.node 47281394160 (.leaf 47256889680) (.leaf 47468519280))) (.node 47788986960 (.node 47670743120 (.leaf 47635177590) (.leaf 47722474800)) (.node 47955267360 (.leaf 47804636880) (.leaf 48032864880))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 29 11 16295479200) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 46791304560 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 29 11 16295479200) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 48537248760 (.node 48420852480 (.node 48324996720 (.node 48246258060 (.leaf 48188059920) .empty) (.leaf 48387596400)) (.node 48498450000 (.leaf 48484341360) (.leaf 48526667280))) (.node 48986205840 (.node 48679510880 (.leaf 48653645040) (.leaf 48860571760)) (.node 49119230160 (.leaf 49041632640) (.leaf 49148329230))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 29 11 16295479200) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 49751095680 (.node 49542489360 (.node 49451790960 (.node 49266257040 (.leaf 49222693520) .empty) (.leaf 49475265840)) (.node 49584815280 (.leaf 49546016520) (.leaf 49740010320))) (.node 49871329200 (.node 49799700720 (.leaf 49759409700) (.leaf 49817607840)) (.node 50014586160 (.leaf 49942957680) (.leaf 50050400400))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 29 11 16295479200) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 49152486240 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 29 11 16295479200) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 48136328240 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 29 11 16295479200) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 45826878240 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 29 11 16295479200) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 41437075680 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 29 11 16295479200) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 33463930500 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 29 11 16295479200) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (29 * maximumGapScale : ℕ) 21
      (11 * (maximumGapScale / 10) : ℕ) 8613324720 =
      [0, 465585120, 465585120, 16761064320, 16761064320, 18623404800, 18623404800, 27935107200, 27935107200, 37246809600, 37246809600, 40040320320, 52611118560, 52611118560, 56335799520, 58663725120, 58663725120, 59594895360, 59594895360, 62853991200, 62853991200] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 29 11 8613324720 = 16295479200 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 29 11 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 29 11 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 29 11 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 29 11 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 29 11 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 29 11 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 29 11 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 29 11 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 29 11 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 29 11 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 29 11 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 29 11 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 29 11 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 29 11 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 29 11 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 29 11 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 29 11 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 29 11 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 29 11 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 29 11 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 29 11 20 phases = true := by
  decide +kernel

theorem exactSample_29_11 :
    ramseyMaxGap ((29 : ℕ) : ℝ) 21 (((11 : ℕ) : ℝ)/10) =
      ((16295479200 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 29 11 (by decide) 16295479200 8613324720 phases ?_ phasesBound witnessGap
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
