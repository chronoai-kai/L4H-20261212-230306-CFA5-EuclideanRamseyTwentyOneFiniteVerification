import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 801841040 (.node 387987600 (.node 232792560 (.node 166280400 (.leaf 38798760) .empty) (.leaf 359770320)) (.node 698377680 (.leaf 594914320) (.leaf 771891120))) (.node 1008767760 (.node 905304400 (.node 897914160 (.leaf 843873030) .empty) (.leaf 931170240)) (.node 1163962800 (.leaf 1064194560) (.leaf 1215694480))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 37 7 18869891040) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 1978736760 (.node 1795828320 (.node 1671873840 (.node 1430011440 (.leaf 1319157840) .empty) (.leaf 1687746060)) (.node 1862340480 (.leaf 1833241410) (.leaf 1962108720))) (.node 2166761520 (.node 2046124080 (.leaf 2017535520) (.leaf 2059318800)) (.node 2306762640 (.leaf 2274204240) (.leaf 2381646960))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 37 7 18869891040) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1246124880 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 37 7 18869891040) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 3026303280 (.node 2715913200 (.node 2693742480 (.node 2638315680 (.leaf 2560718160) .empty) (.leaf 2697654960)) (.node 2968105140 (.leaf 2793510720) (.leaf 2983977360))) (.node 3491888400 (.node 3297894600 (.leaf 3053690640) (.leaf 3425376240)) (.node 3647083440 (.leaf 3618866160) (.leaf 3854010160))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 37 7 18869891040) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 4617052440 (.node 4423058640 (.node 4267863600 (.node 4164400240 (.leaf 4060936880) .empty) (.leaf 4323290400)) (.node 4505220720 (.leaf 4474790320) (.leaf 4578253680))) (.node 5092337250 (.node 4930969680 (.leaf 4689107280) (.leaf 4946841900)) (.node 5199033840 (.leaf 5121436320) (.leaf 5221204560))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 37 7 18869891040) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 3957473520 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 37 7 18869891040) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 2431388960 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 37 7 18869891040) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 5819814000 (.node 5533300080 (.node 5318414640 (.node 5305219920 (.leaf 5276631360) .empty) (.leaf 5425857360)) (.node 5640742800 (.leaf 5565858480) (.leaf 5690484800))) (.node 6052606560 (.node 5952838320 (.node 5936210280 (.leaf 5897411520) .empty) (.leaf 5975009040)) (.node 6227200980 (.leaf 6169002840) (.leaf 6243073200))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 37 7 18869891040) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 7113106000 (.node 6750984240 (.node 6579452880 (.node 6556990440 (.leaf 6312786480) .empty) (.leaf 6684472080)) (.node 6877962000 (.leaf 6850752480) (.leaf 6906179280))) (.node 7555176720 (.node 7320032720 (.leaf 7216569360) (.leaf 7526959440)) (.node 7682154480 (.leaf 7582386240) (.leaf 7748666640))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 37 7 18869891040) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 6285399120 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 37 7 18869891040) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 8480300400 (.node 8205937740 (.node 8120352240 (.node 7948203120 (.leaf 7876148280) .empty) (.leaf 8190065520)) (.node 8380532160 (.leaf 8351433090) (.leaf 8458129680))) (.node 8792395920 (.node 8535727200 (.leaf 8496928440) (.leaf 8684953200)) (.node 8949580640 (.leaf 8899838640) (.leaf 9007281360))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 37 7 18869891040) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 9544494960 (.node 9311702400 (.node 9211934160 (.node 9195306120 (.leaf 9156507360) .empty) (.leaf 9234104880)) (.node 9486296820 (.leaf 9340801470) (.leaf 9502169040))) (.node 9943567920 (.node 9816086280 (.leaf 9571882320) (.leaf 9838548720)) (.node 10109848320 (.leaf 10010080080) (.leaf 10137057840))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 37 7 18869891040) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 9078909840 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 37 7 18869891040) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 7764316560 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 37 7 18869891040) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 5237832600 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 37 7 18869891040) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 21572110560 (.node 21242321100 (.node 21184122960 (.node 10475665200 (.leaf 10372201840) .empty) (.leaf 21226448880)) (.node 21512771280 (.leaf 21494513040) (.leaf 21516683760))) (.node 22151107440 (.node 21936222000 (.node 21903663600 (.leaf 21649708080) .empty) (.leaf 22043664720)) (.node 22248317520 (.leaf 22231689480) (.leaf 22258550160))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 37 7 18869891040) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 22994731760 (.node 22580878320 (.node 22425683280 (.node 22414597920 (.leaf 22377184830) .empty) (.leaf 22538552400)) (.node 22891268400 (.leaf 22780414800) (.leaf 22964301360))) (.node 23215767120 (.node 23146231680 (.leaf 23046463440) (.leaf 23201658480)) (.node 23279256000 (.leaf 23221057860) (.leaf 23305121840))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 37 7 18869891040) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 22348085760 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 37 7 18869891040) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 23850655920 (.node 23438535120 (.node 23395652280 (.node 23366553210 (.leaf 23320337040) .empty) (.leaf 23408585200)) (.node 23615511920 (.leaf 23512048560) (.leaf 23822438640))) (.node 24210426240 (.node 24044145840 (.leaf 23977633680) (.leaf 24171627480)) (.node 24501416940 (.leaf 24443218800) (.leaf 24712768080))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 37 7 18869891040) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 25490785320 (.node 25195317840 (.node 24908803920 (.node 24831206400 (.leaf 24775779600) .empty) (.leaf 25162759440)) (.node 25307876880 (.leaf 25302760560) (.leaf 25410203280))) (.node 25673693760 (.node 25517646000 (.leaf 25507413360) (.leaf 25607181600)) (.node 25797648240 (.leaf 25684779120) (.leaf 25839974160))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 37 7 18869891040) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 24771867120 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 37 7 18869891040) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 23312512080 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 37 7 18869891040) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 26480153700 (.node 26357290960 (.node 26253827600 (.node 26150364240 (.leaf 26046900880) .empty) (.leaf 26305559280)) (.node 26460754320 (.leaf 26405327520) (.leaf 26474862960))) (.node 26625649050 (.node 26571607920 (.leaf 26538351840) (.leaf 26579432880)) (.node 26771144400 (.leaf 26667681040) (.leaf 27109751760))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 37 7 18869891040) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 28090302240 (.node 27760512780 (.node 27469522080 (.node 27430723320 (.leaf 27303241680) .empty) (.leaf 27702314640)) (.node 28030962960 (.leaf 27971863920) (.leaf 28034875440))) (.node 28561856400 (.node 28386998640 (.leaf 28167899760) (.leaf 28421855280)) (.node 28633484880 (.leaf 28566972720) (.leaf 28669299120))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 37 7 18869891040) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 27236729520 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 37 7 18869891040) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 29298606480 (.node 28943874960 (.node 28884184560 (.node 28866277440 (.leaf 28776741840) .empty) (.leaf 28932789600)) (.node 29099070000 (.leaf 29056744080) (.leaf 29246096880))) (.node 29616386800 (.node 29409460080 (.leaf 29305996720) (.leaf 29512923440)) (.node 29733958800 (.leaf 29719850160) (.leaf 29739249540))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 37 7 18869891040) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 30689819160 (.node 30030240240 (.node 29884744890 (.node 29838528720 (.leaf 29830703760) .empty) (.leaf 29926776880)) (.node 30495825360 (.leaf 30368847600) (.leaf 30562337520))) (.node 31019608620 (.node 30874113270 (.leaf 30728617920) (.leaf 30961410480)) (.node 31142471360 (.leaf 31046062320) (.leaf 31293971280))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 37 7 18869891040) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 29797447680 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 37 7 18869891040) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 28749881160 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 37 7 18869891040) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 26039510640 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 37 7 18869891040) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 10165275120 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 37 7 18869891040) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 32008977000 (.node 31820952240 (.node 31646094480 (.node 31460251680 (.leaf 31426995600) .empty) (.leaf 31680951120)) (.node 31892580720 (.leaf 31826068560) (.leaf 31928394960))) (.node 32202970800 (.node 32143280400 (.node 32125373280 (.leaf 32035837680) .empty) (.leaf 32191885440)) (.node 32505192720 (.leaf 32358165840) (.leaf 32557702320))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 37 7 18869891040) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 33097624560 (.node 32993054640 (.node 32875482640 (.node 32772019280 (.leaf 32668555920) .empty) (.leaf 32978946000)) (.node 33056543520 (.leaf 32998345380) (.leaf 33089799600))) (.node 33328134840 (.node 33185872720 (.leaf 33143840730) (.leaf 33289336080)) (.node 33627943440 (.leaf 33453660240) (.leaf 33754921200))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 37 7 18869891040) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 32565092560 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 37 7 18869891040) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 34553067120 (.node 34220506320 (.node 33987713760 (.node 33910116240 (.leaf 33821433360) .empty) (.leaf 34133209110)) (.node 34305158160 (.leaf 34278704460) (.leaf 34401567200))) (.node 34905190320 (.node 34686091440 (.leaf 34608493920) (.leaf 34719347520)) (.node 35085164400 (.leaf 34940046960) (.leaf 35151676560))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 37 7 18869891040) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 35824188400 (.node 35450981280 (.node 35384469120 (.node 35294933520 (.leaf 35268072840) .empty) (.leaf 35402376240)) (.node 35509818960 (.leaf 35462066640) (.leaf 35617261680))) (.node 36252150480 (.node 36031115120 (.leaf 35927651760) (.leaf 36238041840)) (.node 36315639360 (.leaf 36257441220) (.leaf 36348895440))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 37 7 18869891040) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 35187490800 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 37 7 18869891040) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 33779425680 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 37 7 18869891040) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 37392304950 (.node 37038521520 (.node 36887039280 (.node 36712756080 (.leaf 36587230680) .empty) (.leaf 37014017040)) (.node 37169212080 (.leaf 37080529200) (.leaf 37246809600))) (.node 37660663040 (.node 37564254000 (.node 37537800300 (.leaf 37479602160) .empty) (.leaf 37612626480)) (.node 37867589760 (.leaf 37812162960) (.leaf 37945187280))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 37 7 18869891040) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 38554029360 (.node 38410772400 (.node 38312754480 (.node 38199142800 (.leaf 38164286160) .empty) (.leaf 38344260240)) (.node 38520321840 (.leaf 38446586640) (.leaf 38527168680))) (.node 38768914800 (.node 38710077120 (.leaf 38661472080) (.leaf 38721162480)) (.node 39083284240 (.leaf 38876357520) (.leaf 39186747600))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 37 7 18869891040) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 37978443360 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 37 7 18869891040) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 39971851920 (.node 39607991280 (.node 39516537060 (.node 39511246320 (.leaf 39497137680) .empty) (.leaf 39574735200)) (.node 39807527760 (.leaf 39652332720) (.leaf 39846326520))) (.node 40505905440 (.node 40339625040 (.leaf 40273112880) (.leaf 40428307920)) (.node 40651400790 (.leaf 40622301720) (.leaf 40712832160))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 37 7 18869891040) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 41603356080 (.node 41204283120 (.node 40871722320 (.node 40823349840 (.leaf 40796896140) .empty) (.leaf 41126685600)) (.node 41458238640 (.leaf 41237539200) (.leaf 41571850320))) (.node 41786264520 (.node 41669868240 (.leaf 41640769170) (.leaf 41779417680)) (.node 41920567920 (.leaf 41813125200) (.leaf 42028010640))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 37 7 18869891040) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 40738698000 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 37 7 18869891040) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 39290210960 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 37 7 18869891040) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 36548431920 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 37 7 18869891040) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 42867087120 (.node 42770342160 (.node 42549306800 (.node 42445843440 (.leaf 42342380080) .empty) (.leaf 42756233520)) (.node 42833831040 (.leaf 42775632900) (.leaf 42846083280))) (.node 43586983440 (.node 43230947760 (.node 43105422360 (.leaf 42911428560) .empty) (.leaf 43532208720)) (.node 43687403760 (.leaf 43598720880) (.leaf 43765001280))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 37 7 18869891040) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 44717334480 (.node 44385781440 (.node 44082445680 (.node 43997793840 (.leaf 43971928000) .empty) (.leaf 44130818160)) (.node 44496635040 (.leaf 44463378960) (.leaf 44662915440))) (.node 44928964080 (.node 44862451920 (.leaf 44754369660) (.leaf 44899865010)) (.node 45045360360 (.leaf 45038513520) (.leaf 45072221040))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 37 7 18869891040) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 43910496630 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 37 7 18869891040) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 45860134320 (.node 45498012560 (.node 45287106480 (.node 45187622480 (.leaf 45179663760) .empty) (.leaf 45394549200)) (.node 45704939280 (.leaf 45601475920) (.leaf 45808402640))) (.node 46092926880 (.node 46029438000 (.leaf 46015329360) (.leaf 46034728740)) (.node 46126182960 (.leaf 46105179120) (.leaf 46170524400))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 37 7 18869891040) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 47379412080 (.node 46946499600 (.node 46846079280 (.node 46706652720 (.leaf 46364518200) .empty) (.leaf 46857816720)) (.node 47231023840 (.leaf 47024097120) (.leaf 47341541520))) (.node 47722474800 (.node 47644877280 (.leaf 47389914000) (.leaf 47683676040)) (.node 47922011280 (.leaf 47755730880) (.leaf 48013465500))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 37 7 18869891040) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 46325719440 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 37 7 18869891040) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 45084159120 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 37 7 18869891040) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 48757108400 (.node 48438759600 (.node 48304456200 (.node 48297609360 (.leaf 48188059920) .empty) (.leaf 48343254960)) (.node 48546202320 (.leaf 48446718320) (.leaf 48653645040))) (.node 49002833880 (.node 48860571760 (.leaf 48761087760) (.leaf 48964035120)) (.node 49119230160 (.leaf 49067498480) (.leaf 49235626440))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 37 7 18869891040) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 49965748560 (.node 49429620240 (.node 49352022720 (.node 49293824580 (.leaf 49288533840) .empty) (.leaf 49385278800)) (.node 49623614040 (.leaf 49584815280) (.leaf 49917376080))) (.node 50283192960 (.node 50116912560 (.leaf 50105175120) (.leaf 50205595440)) (.node 50638507920 (.leaf 50600637360) (.leaf 50649009840))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 37 7 18869891040) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 49274425200 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 37 7 18869891040) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 51602350800 (.node 51272561340 (.node 51136765680 (.node 51014826720 (.leaf 50981570640) .empty) (.leaf 51181107120)) (.node 51447155760 (.leaf 51418056690) (.leaf 51563552040))) (.node 51912740880 (.node 51705814160 (.leaf 51697855440) (.leaf 51805298160)) (.node 52020183600 (.leaf 52016204240) (.leaf 52119667600))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 37 7 18869891040) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 52644374640 (.node 52533521040 (.node 52378326000 (.node 52326594320 (.leaf 52261929720) .empty) (.leaf 52407425070)) (.node 52552920420 (.leaf 52547629680) (.leaf 52611118560))) (.node 53176471920 (.node 52843911120 (.leaf 52688716080) (.leaf 52882709880)) (.node 53364270960 (.leaf 53224844400) (.leaf 53542288800))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 37 7 18869891040) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 52223130960 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 37 7 18869891040) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 50942771880 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 37 7 18869891040) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 48158960850 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 37 7 18869891040) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 42135453360 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 37 7 18869891040) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 31349398080 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 37 7 18869891040) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (37 * maximumGapScale : ℕ) 21
      (7 * (maximumGapScale / 10) : ℕ) 50105175120 =
      [0, 82162080, 1506304800, 7285037760, 10133323200, 11667015360, 12735122400, 19992772800, 20704844160, 25059434400, 25415470080, 26867000160, 31906274400, 34398524160, 34398524160, 53268415200, 55404629280, 65537952480, 68742273600, 71371460160, 73151638560] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 37 7 50105175120 = 18869891040 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 37 7 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 37 7 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 37 7 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 37 7 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 37 7 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 37 7 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 37 7 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 37 7 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 37 7 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 37 7 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 37 7 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 37 7 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 37 7 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 37 7 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 37 7 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 37 7 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 37 7 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 37 7 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 37 7 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 37 7 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 37 7 20 phases = true := by
  decide +kernel

theorem exactSample_37_7 :
    ramseyMaxGap ((37 : ℕ) : ℝ) 21 (((7 : ℕ) : ℝ)/10) =
      ((18869891040 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 37 7 (by decide) 18869891040 50105175120 phases ?_ phasesBound witnessGap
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
