import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 543182640 (.node 340235280 (.node 271591320 (.node 232792560 (.leaf 196978320) .empty) (.leaf 299304720)) (.node 407386980 (.leaf 369729360) (.leaf 465585120))) (.node 960269310 (.node 814773960 (.node 801841040 (.leaf 698377680) .empty) (.leaf 931170240)) (.node 1163962800 (.leaf 1036985040) (.leaf 1290940560))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 37 59 19864965120) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 1920538620 (.node 1629547920 (.node 1544896080 (.node 1513151640 (.leaf 1417918320) .empty) (.leaf 1603682080)) (.node 1729316160 (.leaf 1703061360) (.leaf 1784742960))) (.node 2043401360 (.node 1972610640 (.leaf 1939938000) (.leaf 2028620880)) (.node 2161645200 (.leaf 2130947280) (.leaf 2294669520))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 37 59 19864965120) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1396755360 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 37 59 19864965120) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 3159327600 (.node 2754711960 (.node 2593974240 (.node 2560718160 (.leaf 2505943440) .empty) (.leaf 2618916300)) (.node 3026303280 (.leaf 2845242400) (.leaf 3097931760))) (.node 3647083440 (.node 3284961680 (.leaf 3181498320) (.leaf 3300176880)) (.node 3957473520 (.leaf 3724680960) (.leaf 3996272280))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 37 59 19864965120) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 4642157520 (.node 4267863600 (.node 4132067940 (.node 4086802720 (.leaf 4064916240) .empty) (.leaf 4190266080)) (.node 4526522000 (.leaf 4423058640) (.leaf 4589339040))) (.node 4966241280 (.node 4684950270 (.leaf 4655851200) (.leaf 4888643760)) (.node 5021668080 (.leaf 5015621520) (.leaf 5031900720))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 37 59 19864965120) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 4023985680 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 37 59 19864965120) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 2405523120 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 37 59 19864965120) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 5768082320 (.node 5453997120 (.node 5396554800 (.node 5269577040 (.leaf 5237832600) .empty) (.leaf 5436390960)) (.node 5523532560 (.leaf 5509423920) (.leaf 5664618960))) (.node 6019350480 (.node 5886326160 (.node 5819814000 (.leaf 5790714930) .empty) (.leaf 5998885200)) (.node 6207801600 (.leaf 6130204080) (.leaf 6236390160))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 37 59 19864965120) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 6906179280 (.node 6505939440 (.node 6440594160 (.node 6388862480 (.leaf 6343597260) .empty) (.leaf 6479392920)) (.node 6822612720 (.leaf 6750984240) (.leaf 6884008560))) (.node 7371764400 (.node 7009642640 (.leaf 6965869680) (.leaf 7216569360)) (.node 7572605040 (.leaf 7449361920) (.leaf 7630422800))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 37 59 19864965120) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 6285399120 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 37 59 19864965120) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 8314020000 (.node 7881690960 (.node 7789597200 (.node 7748666640 (.leaf 7720953240) .empty) (.leaf 7856748900)) (.node 8147739600 (.leaf 7914947040) (.leaf 8251202960))) (.node 8690922240 (.node 8555126580 (.leaf 8366838480) (.leaf 8613324720)) (.node 8756581680 (.leaf 8746349040) (.leaf 8867280240))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 37 59 19864965120) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 9492763280 (.node 9078909840 (.node 8962513560 (.node 8923714800 (.leaf 8879373360) .empty) (.leaf 8994258000)) (.node 9248213520 (.leaf 9121235760) (.leaf 9375191280))) (.node 9708819120 (.node 9544494960 (.leaf 9515395890) (.leaf 9660891240)) (.node 9744031440 (.leaf 9723566160) (.leaf 9932482560))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 37 59 19864965120) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 8871983120 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 37 59 19864965120) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 7682154480 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 37 59 19864965120) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 5142599280 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 37 59 19864965120) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 10734323600 (.node 10503052560 (.node 10204073880 (.node 10165275120 (.leaf 10068278220) .empty) (.leaf 10372201840)) (.node 10621160550 (.leaf 10608689520) (.leaf 10690550640))) (.node 11174042880 (.node 10941250320 (.node 10769718960 (.leaf 10741713840) .empty) (.leaf 11039268240)) (.node 11606371920 (.leaf 11406835440) (.leaf 11613762160))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 37 59 19864965120) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 12415603200 (.node 11975883920 (.node 11739396240 (.node 11726925210 (.leaf 11657535120) .empty) (.leaf 11872420560)) (.node 12182810640 (.leaf 12038700960) (.leaf 12279807540))) (.node 12648395760 (.node 12624519600 (.leaf 12604054320) (.leaf 12639266640)) (.node 12803590800 (.leaf 12687194520) (.leaf 12845916720))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 37 59 19864965120) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 11639628000 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 37 59 19864965120) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 13433500080 (.node 13269175920 (.node 13217444240 (.node 13099872240 (.leaf 12972894480) .empty) (.leaf 13226850000)) (.node 13385572200 (.leaf 13353827760) (.leaf 13424370960))) (.node 13657163520 (.node 13468712400 (.leaf 13448247120) (.leaf 13591504080)) (.node 13851157320 (.leaf 13792959180) (.leaf 14034065760))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 37 59 19864965120) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 14665931280 (.node 14459004560 (.node 14415231600 (.node 14333370480 (.leaf 14200346160) .empty) (.leaf 14433138720)) (.node 14599419120 (.leaf 14466394800) (.leaf 14627132520))) (.node 15303047760 (.node 14898723840 (.leaf 14775480720) (.leaf 15131516400)) (.node 15382216080 (.leaf 15338443120) (.leaf 15451606170))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 37 59 19864965120) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 14096882800 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 37 59 19864965120) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 12855322480 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 37 59 19864965120) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 16140284160 (.node 15907491600 (.node 15597101520 (.node 15572597040 (.leaf 15569714160) .empty) (.leaf 15868692840)) (.node 16004488500 (.leaf 15959223280) (.leaf 16062686640))) (.node 16528271760 (.node 16328735280 (.leaf 16217881680) (.leaf 16349200560)) (.node 16580003440 (.leaf 16557370830) (.leaf 16697575440))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 37 59 19864965120) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 17316185040 (.node 17149051920 (.node 17078508720 (.node 16951530960 (.leaf 16894088640) .empty) (.leaf 17110253160)) (.node 17200783600 (.leaf 17193393360) (.leaf 17205486480))) (.node 17692234560 (.node 17381844480 (.leaf 17326417680) (.leaf 17459442000)) (.node 17758746720 (.leaf 17705928240) (.leaf 17821563760))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 37 59 19864965120) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 16824553200 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 37 59 19864965120) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 18442343920 (.node 18283169520 (.node 18191075760 (.node 18157819680 (.leaf 18080222160) .empty) (.leaf 18216017820)) (.node 18351813480 (.leaf 18324100080) (.leaf 18390612240))) (.node 18856197360 (.node 18623404800 (.leaf 18500161680) (.leaf 18701002320)) (.node 19166587440 (.leaf 19063124080) (.leaf 19188758160))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 37 59 19864965120) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 20053416240 (.node 19836376560 (.node 19729169460 (.node 19593373800 (.leaf 19321782480) .empty) (.leaf 19787367600)) (.node 19864965120 (.leaf 19842142320) (.leaf 19942562640))) (.node 20217138480 (.node 20105925840 (.leaf 20073881520) (.leaf 20186440560)) (.node 20282051790 (.leaf 20252952720) (.leaf 20304684400))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 37 59 19864965120) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 19250154000 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 37 59 19864965120) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 17925027120 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 37 59 19864965120) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 15464077200 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 37 59 19864965120) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 10010080080 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 37 59 19864965120) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 21040866000 (.node 20744403680 (.node 20636375760 (.node 20618769600 (.leaf 20563342800) .empty) (.leaf 20676211920)) (.node 20834934120 (.leaf 20803189680) (.leaf 20930167440))) (.node 21387816450 (.node 21106525440 (.node 21057145200 (.leaf 21051098640) .empty) (.leaf 21184122960)) (.node 21546244720 (.leaf 21416915520) (.leaf 21649708080))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 37 59 19864965120) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 22425683280 (.node 22048781040 (.node 21985964000 (.node 21940698780 (.leaf 21882500640) .empty) (.leaf 22007850480)) (.node 22115293200 (.leaf 22076494440) (.leaf 22348085760))) (.node 22787805040 (.node 22493581110 (.leaf 22464482040) (.leaf 22772589840)) (.node 22913439120 (.leaf 22891268400) (.leaf 22974834960))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 37 59 19864965120) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 21804903120 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 37 59 19864965120) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 23941819440 (.node 23512048560 (.node 23453850420 (.node 23318054760 (.leaf 23227524320) .empty) (.leaf 23478792480)) (.node 23667243600 (.leaf 23566823280) (.leaf 23911121520))) (.node 24152228100 (.node 24044145840 (.leaf 24029365360) (.leaf 24132828720)) (.node 24343450560 (.leaf 24288023760) (.leaf 24369705360))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 37 59 19864965120) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 25141596480 (.node 24676011360 (.node 24639254640 (.node 24559615080 (.leaf 24527870640) .empty) (.leaf 24654848400)) (.node 24908803920 (.leaf 24781826160) (.leaf 25035781680))) (.node 25665379740 (.node 25374389040 (.leaf 25257992760) (.leaf 25529584080)) (.node 25773462000 (.leaf 25703037360) (.leaf 25875788400))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 37 59 19864965120) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 24443218800 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 37 59 19864965120) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 23046463440 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 37 59 19864965120) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 53808337440 (.node 26699515920 (.node 26338815360 (.node 26305559280 (.leaf 26218262070) .empty) (.leaf 26638120080)) (.node 53619886320 (.leaf 26771144400) (.leaf 53687784150))) (.node 54672995520 (.node 54169038000 (.node 54107642160 (.leaf 53966792880) .empty) (.leaf 54240666480)) (.node 54793548810 (.leaf 54706251600) (.leaf 54861446640))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 37 59 19864965120) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 55870214400 (.node 55482226800 (.node 55308773520 (.node 55238348880 (.leaf 55136022480) .empty) (.leaf 55346431140)) (.node 55753818120 (.leaf 55637421840) (.leaf 55849051440))) (.node 56335799520 (.node 56103006960 (.leaf 55976029200) (.leaf 56229984720)) (.node 56372556240 (.leaf 56356962480) (.leaf 56452195800))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 37 59 19864965120) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 55105324560 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 37 59 19864965120) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 57533018400 (.node 57069991440 (.node 56917780920 (.node 56859582780 (.leaf 56723787120) .empty) (.leaf 56967665040)) (.node 57344567280 (.leaf 57100689360) (.leaf 57499762320))) (.node 58098371760 (.node 57965347440 (.leaf 57693756120) (.leaf 58036975920)) (.node 58224005840 (.leaf 58120542480) (.leaf 58239221040))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 37 59 19864965120) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 59071112100 (.node 58963029840 (.node 58896517680 (.node 58663725120 (.leaf 58586127600) .empty) (.leaf 58935316440)) (.node 59025846880 (.leaf 59003960400) (.leaf 59033454480))) (.node 59465566160 (.node 59206907760 (.leaf 59129310240) (.leaf 59362102800)) (.node 59623994430 (.leaf 59594895360) (.leaf 59827687920))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 37 59 19864965120) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 58518229770 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 37 59 19864965120) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 56568592080 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 37 59 19864965120) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 26150364240 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 37 59 19864965120) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 60393041280 (.node 60208621200 (.node 60081643440 (.node 59970944880 (.leaf 59960712240) .empty) (.leaf 60176876760)) (.node 60335598960 (.leaf 60267407200) (.leaf 60375435120))) (.node 60758858160 (.node 60636335760 (.node 60603663120 (.leaf 60448468080) .empty) (.leaf 60707126480)) (.node 60825370320 (.leaf 60794672400) (.leaf 60905885040))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 37 59 19864965120) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 61690028400 (.node 61257699360 (.node 61169668560 (.node 61146845760 (.leaf 61069248240) .empty) (.leaf 61224443280)) (.node 61418437080 (.leaf 61282641420) (.leaf 61508967520))) (.node 61948686800 (.node 61823052720 (.leaf 61761656880) (.leaf 61845223440)) (.node 62388406080 (.leaf 62310808560) (.leaf 62621198640))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 37 59 19864965120) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 60958394640 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 37 59 19864965120) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 63305882640 (.node 62931588720 (.node 62795793060 (.node 62728641360 (.leaf 62687710800) .empty) (.leaf 62853991200)) (.node 63190247120 (.leaf 63086783760) (.leaf 63253064160))) (.node 63629966400 (.node 63348675390 (.leaf 63319576320) (.leaf 63552368880)) (.node 63685393200 (.leaf 63679346640) (.leaf 63695625840))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 37 59 19864965120) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 64173149040 (.node 63933302160 (.node 63862758960 (.node 63818417520 (.leaf 63811027280) .empty) (.leaf 63901557720)) (.node 64100116080 (.leaf 64060279920) (.leaf 64117722240))) (.node 64454440050 (.node 64328344080 (.leaf 64187257680) (.leaf 64431807440)) (.node 64662610320 (.leaf 64483539120) (.leaf 64683075600))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 37 59 19864965120) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 63806324400 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 37 59 19864965120) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 62659997400 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 37 59 19864965120) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 65439213840 (.node 65104319280 (.node 65007322380 (.node 64949124240 (.leaf 64871526720) .empty) (.leaf 65052587600)) (.node 65169664560 (.leaf 65143118040) (.leaf 65414709360))) (.node 65560204710 (.node 65531105640 (.leaf 65442096720) (.leaf 65547733680)) (.node 65673367760 (.leaf 65629594800) (.leaf 65880294480))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 37 59 19864965120) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 66545416080 (.node 66384678360 (.node 66294147920 (.node 66236330160 (.leaf 66113087040) .empty) (.leaf 66345879600)) (.node 66453322320 (.leaf 66412391760) (.leaf 66520474020))) (.node 66914928080 (.node 66596579280 (.leaf 66578672160) (.leaf 66811464720)) (.node 67218851700 (.leaf 66977745120) (.leaf 67277049840))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 37 59 19864965120) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 66035489520 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 37 59 19864965120) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 67794366640 (.node 67626238680 (.node 67543098480 (.node 67420306800 (.leaf 67410074160) .empty) (.leaf 67587439920)) (.node 67742634960 (.leaf 67657983120) (.leaf 67784960880))) (.node 68165894160 (.node 68038916400 (.leaf 67911938640) (.leaf 68156488400)) (.node 68324616360 (.leaf 68208220080) (.leaf 68372544240))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 37 59 19864965120) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 69284885670 (.node 69035926960 (.node 68732003340 (.node 68596207680 (.leaf 68407756560) .empty) (.leaf 68829000240)) (.node 69166777680 (.leaf 69139390320) (.leaf 69272414640))) (.node 69405438960 (.node 69372182880 (.leaf 69354275760) (.leaf 69398048720)) (.node 69702993360 (.leaf 69604975440) (.leaf 69837768000))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 37 59 19864965120) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 68387291280 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 37 59 19864965120) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 67354647360 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 37 59 19864965120) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 64793929200 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 37 59 19864965120) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 59954665680 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 37 59 19864965120) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 20408147760 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 37 59 19864965120) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (37 * maximumGapScale : ℕ) 21
      (59 * (maximumGapScale / 10) : ℕ) 2754711960 =
      [0, 5819814000, 25684779120, 25684779120, 27624717120, 30457026600, 32086574520, 40389509160, 46403316960, 49662412800, 54745050360, 55288233000, 56335799520, 57422164800, 63241978800, 65414709360, 68557408920, 69643774200, 71273322120, 73523650200, 82912950120] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 37 59 2754711960 = 19864965120 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 37 59 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 37 59 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 37 59 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 37 59 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 37 59 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 37 59 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 37 59 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 37 59 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 37 59 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 37 59 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 37 59 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 37 59 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 37 59 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 37 59 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 37 59 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 37 59 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 37 59 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 37 59 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 37 59 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 37 59 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 37 59 20 phases = true := by
  decide +kernel

theorem exactSample_37_59 :
    ramseyMaxGap ((37 : ℕ) : ℝ) 21 (((59 : ℕ) : ℝ)/10) =
      ((19864965120 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 37 59 (by decide) 19864965120 2754711960 phases ?_ phasesBound witnessGap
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
