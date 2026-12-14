import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 565353360 (.node 232792560 (.node 166280400 (.leaf 36756720) (.leaf 190466640)) (.node 349188840 (.leaf 268606800) (.leaf 523783260))) (.node 964426320 (.node 770006160 (.leaf 698377680) (.leaf 931170240)) (.node 1163962800 (.leaf 1047566520) (.leaf 1363499280))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 45 53 25141596480) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 2394437760 (.node 2036934900 (.node 1862340480 (.leaf 1629547920) (.leaf 1925829360)) (.node 2211529320 (.leaf 2095133040) (.leaf 2327925600))) (.node 3192583680 (.node 2658736080 (.leaf 2560718160) (.leaf 3026303280)) (.node 3425376240 (.leaf 3375492120) .empty)))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 45 53 25141596480) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1502570160 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 45 53 25141596480) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 4539454920 (.node 3957473520 (.node 3661192080 (.leaf 3550086540) (.leaf 3724680960)) (.node 4223522160 (.leaf 4084451280) (.leaf 4423058640))) (.node 5021668080 (.node 4655851200 (.leaf 4622595120) (.leaf 4888643760)) (.node 5318414640 (.leaf 5063238180) .empty)))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 45 53 25141596480) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 5901976080 (.node 5557922370 (.node 5420741040 (.leaf 5396554800) (.leaf 5550264720)) (.node 5847201360 (.leaf 5819814000) (.leaf 5874588720))) (.node 6321213360 (.node 6052606560 (.leaf 5929363440) (.leaf 6285399120)) (.node 6576389820 (.leaf 6401795400) .empty)))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 45 53 25141596480) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 5354228880 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 45 53 25141596480) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 3491888400 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 45 53 25141596480) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 7324012080 (.node 6983776800 (.node 6822612720 (.leaf 6750984240) (.leaf 6850752480)) (.node 7131917520 (.leaf 7071074010) (.leaf 7216569360))) (.node 7682154480 (.node 7565758200 (.leaf 7555176720) (.leaf 7648898400)) (.node 7914947040 (.leaf 7825411440) .empty)))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 45 53 25141596480) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 8679836880 (.node 8380532160 (.node 8172244080 (.leaf 8147739600) (.leaf 8326810800)) (.node 8584225650 (.leaf 8447044320) (.leaf 8613324720))) (.node 9311702400 (.node 9078909840 (.leaf 8828210160) (.leaf 9290539440)) (.node 9477982800 (.leaf 9428098680) .empty)))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 45 53 25141596480) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 8089541460 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 45 53 25141596480) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 10475665200 (.node 9893683800 (.node 9713798640 (.leaf 9602693100) (.leaf 9877055760)) (.node 10097377290 (.leaf 10010080080) (.leaf 10276128720))) (.node 10941250320 (.node 10675201680 (.leaf 10592061480) (.leaf 10708457760)) (.node 11063772720 (.leaf 11025902160) .empty)))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 45 53 25141596480) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 12064132080 (.node 11610528930 (.node 11406835440 (.leaf 11115844740) (.leaf 11449161360)) (.node 12009357360 (.leaf 11872420560) (.leaf 12036744720))) (.node 12803590800 (.node 12105213120 (.leaf 12091519440) (.leaf 12454401960)) (.node 13184524080 (.leaf 12903359040) .empty)))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 45 53 25141596480) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 11074274640 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 45 53 25141596480) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 9544494960 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 45 53 25141596480) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 6617959920 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 45 53 25141596480) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 13967553600 (.node 13685752080 (.node 13607783280 (.leaf 13376618640) (.leaf 13618364760)) (.node 13878018000 (.leaf 13734761040) (.leaf 13934297520))) (.node 14433138720 (.node 14333370480 (.leaf 14200346160) (.leaf 14379417360)) (.node 14732443440 (.leaf 14665931280) (.leaf 14880816720))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 45 53 25141596480) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 30894898320 (.node 30550600080 (.node 30495825360 (.leaf 15131516400) (.leaf 30523212720)) (.node 30728617920 (.leaf 30577987440) (.leaf 30845014200))) (.node 31194203040 (.node 30997224720 (.leaf 30961410480) (.leaf 31077806760)) (.node 31293971280 (.leaf 31252401180) .empty)))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 45 53 25141596480) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 14919886800 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 45 53 25141596480) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 32324909760 (.node 31892580720 (.node 31659788160 (.leaf 31498624080) (.leaf 31747085370)) (.node 32231188080 (.leaf 32000023440) (.leaf 32241769560))) (.node 32654447280 (.node 32501422800 (.leaf 32358165840) (.leaf 32590958400)) (.node 32823750960 (.leaf 32765552820) .empty)))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 45 53 25141596480) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 33966550800 (.node 33260237010 (.node 33117804720 (.leaf 33056543520) (.leaf 33123055680)) (.node 33355848240 (.leaf 33289336080) (.leaf 33754921200))) (.node 34220506320 (.node 34104110040 (.leaf 33987713760) (.leaf 34153994160)) (.node 34389810000 (.leaf 34278704460) .empty)))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 45 53 25141596480) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 33002822160 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 45 53 25141596480) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 31426995600 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 45 53 25141596480) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 35617261680 (.node 34952140080 (.node 34686091440 (.leaf 34553067120) (.leaf 34773388650)) (.node 35351213040 (.leaf 35268072840) (.leaf 35384469120))) (.node 35791856100 (.node 35739784080 (.leaf 35701913520) (.leaf 35750286000)) (.node 36125172720 (.leaf 36082846800) .empty)))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 45 53 25141596480) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 37130413320 (.node 36712756080 (.node 36657981360 (.leaf 36548431920) (.leaf 36685368720)) (.node 36781224480 (.leaf 36740143440) (.leaf 37014017040))) (.node 37579370400 (.node 37479602160 (.leaf 37305007740) (.leaf 37551230640)) (.node 37860535440 (.leaf 37799691930) .empty)))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 45 53 25141596480) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 36286540290 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 45 53 25141596480) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 38631312720 (.node 38377516320 (.node 38283794640 (.leaf 38052630000) (.leaf 38294376120)) (.node 38554029360 (.leaf 38410772400) (.leaf 38610308880))) (.node 39109150080 (.node 38876357520 (.leaf 38643564960) (.leaf 39055428720)) (.node 39408454800 (.leaf 39341942640) .empty)))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 45 53 25141596480) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 40559626800 (.node 40058227440 (.node 39807527760 (.leaf 39595898160) (.leaf 40019157360)) (.node 40273112880 (.leaf 40206600720) (.leaf 40505905440))) (.node 41004746640 (.node 40738698000 (.leaf 40605673680) (.leaf 40971490560)) (.node 41204283120 (.leaf 41061026160) .empty)))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 45 53 25141596480) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 39556828080 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 45 53 25141596480) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 37945187280 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 45 53 25141596480) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 34453298880 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 45 53 25141596480) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 13269175920 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 45 53 25141596480) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 42601038480 (.node 41802892560 (.node 41669868240 (.leaf 41320679400) (.leaf 41754520080)) (.node 42135453360 (.leaf 42035685120) (.leaf 42177779280))) (.node 42874912080 (.node 42833831040 (.leaf 42820137360) (.leaf 42847524720)) (.node 43066623600 (.leaf 42902299440) (.leaf 43489882800))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 45 53 25141596480) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 44463378960 (.node 44144820720 (.node 43913142000 (.leaf 43864769520) (.leaf 43997793840)) (.node 44263842480 (.leaf 44230586400) (.leaf 44346982680))) (.node 45061988400 (.node 44841666870 (.leaf 44662915440) (.leaf 44928964080)) (.node 45336351060 (.leaf 45225245520) .empty)))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 45 53 25141596480) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 43532208720 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 45 53 25141596480) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 46259207280 (.node 45627341760 (.node 45510945480 (.leaf 45461061360) (.leaf 45609434640)) (.node 45860134320 (.leaf 45648504720) (.leaf 46110834000))) (.node 46612233360 (.node 46354818510 (.leaf 46325719440) (.leaf 46558512000)) (.node 46791304560 (.leaf 46766800080) .empty)))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 45 53 25141596480) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 47722474800 (.node 47290145760 (.node 47113632720 (.leaf 47024097120) (.leaf 47256889680)) (.node 47383867440 (.leaf 47373285960) (.leaf 47615032080))) (.node 48116431440 (.node 47867970150 (.leaf 47807126640) (.leaf 48088291680)) (.node 48321084240 (.leaf 48188059920) .empty)))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 45 53 25141596480) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 46849502700 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 45 53 25141596480) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 45394549200 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 45 53 25141596480) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 49064455440 (.node 48886437600 (.node 48617830800 (.leaf 48537248760) (.leaf 48653645040)) (.node 49009680720 (.leaf 48982293360) (.leaf 49037068080))) (.node 49542489360 (.node 49381121790 (.leaf 49119230160) (.leaf 49518303120)) (.node 49658328720 (.leaf 49584815280) .empty)))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 45 53 25141596480) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 50894273430 (.node 50316449040 (.node 50050400400 (.leaf 49917376080) (.leaf 50283192960)) (.node 50515985520 (.leaf 50399589240) (.leaf 50715522000))) (.node 51388957620 (.node 51214363200 (.leaf 50981570640) (.leaf 51277852080)) (.node 51513667920 (.leaf 51447155760) .empty)))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 45 53 25141596480) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 49875805980 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 45 53 25141596480) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 52611118560 (.node 51912740880 (.node 51746460480 (.leaf 51701111280) (.leaf 51796344600)) (.node 52378326000 (.leaf 52280308080) (.leaf 52544606400))) (.node 53013214800 (.node 52843911120 (.leaf 52727514840) (.leaf 52902109260)) (.node 53309496240 (.leaf 53076703680) .empty)))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 45 53 25141596480) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 54240666480 (.node 53667638640 (.node 53436474000 (.leaf 53425892520) (.leaf 53575544880)) (.node 54007873920 (.leaf 53775081360) (.leaf 54169038000))) (.node 54589855320 (.node 54415260900 (.leaf 54373690800) (.leaf 54473459040)) (.node 54706251600 (.leaf 54670437360) .empty)))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 45 53 25141596480) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 53342752320 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 45 53 25141596480) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 51563552040 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 45 53 25141596480) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 48362654340 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 45 53 25141596480) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 55570909680 (.node 55171836720 (.node 54939044160 (.leaf 54772763760) (.leaf 55144449360)) (.node 55226611440 (.leaf 55199224080) (.leaf 55404629280))) (.node 55870214400 (.node 55673236080 (.leaf 55637421840) (.leaf 55753818120)) (.node 55969982640 (.leaf 55928412540) .empty)))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 45 53 25141596480) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 57000921120 (.node 56676034800 (.node 56335799520 (.leaf 56174635440) (.leaf 56568592080)) (.node 56907199440 (.leaf 56768128560) (.leaf 56917780920))) (.node 57330458640 (.node 57177434160 (.leaf 57034177200) (.leaf 57266969760)) (.node 57499762320 (.leaf 57441564180) .empty)))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 45 53 25141596480) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 56103006960 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 45 53 25141596480) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 58830005520 (.node 57965347440 (.node 57799067040 (.leaf 57793816080) (.leaf 57936248370)) (.node 58642562160 (.leaf 58430932560) (.leaf 58780121400))) (.node 59129310240 (.node 58954715820 (.leaf 58896517680) (.leaf 59065821360)) (.node 59362102800 (.leaf 59229078480) .empty)))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 45 53 25141596480) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 60467867460 (.node 60027224400 (.node 59827687920 (.leaf 59628151440) (.leaf 59944084200)) (.node 60293273040 (.leaf 60060480480) (.leaf 60426297360))) (.node 60825370320 (.node 60758858160 (.leaf 60685344720) (.leaf 60801184080)) (.node 61224443280 (.leaf 60962551650) .empty)))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 45 53 25141596480) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 59449400010 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 45 53 25141596480) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 57732554880 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 45 53 25141596480) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 61981019100 (.node 61457235840 (.node 61361380080 (.leaf 61333992720) (.leaf 61388767440)) (.node 61725842640 (.leaf 61690028400) (.leaf 61806424680))) (.node 62272009800 (.node 62227242000 (.leaf 62155613520) (.leaf 62255381760)) (.node 62536546800 (.leaf 62475703290) .empty)))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 45 53 25141596480) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 63307324080 (.node 63053527680 (.node 62959806000 (.leaf 62728641360) (.leaf 62970387480)) (.node 63230040720 (.leaf 63086783760) (.leaf 63286320240))) (.node 63731440080 (.node 63494170740 (.leaf 63319576320) (.leaf 63552368880)) (.node 63988854930 (.leaf 63785161440) .empty)))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 45 53 25141596480) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 62621198640 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 45 53 25141596480) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 64882612080 (.node 64483539120 (.node 64232839440 (.leaf 64084466160) (.leaf 64271909520)) (.node 64734238800 (.leaf 64695168720) (.leaf 64832727960))) (.node 65281685040 (.node 65181916800 (.leaf 64949124240) (.leaf 65235638160)) (.node 65647501920 (.leaf 65414709360) .empty)))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 45 53 25141596480) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 66711696480 (.node 66198852720 (.node 65996690760 (.leaf 65880294480) (.leaf 66113087040)) (.node 66430531440 (.leaf 66345879600) (.leaf 66478903920))) (.node 67468761360 (.node 66853790640 (.leaf 66811464720) (.leaf 67277049840)) (.node 67509842400 (.leaf 67496148720) .empty)))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 45 53 25141596480) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 65680758000 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 45 53 25141596480) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 64017954000 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 45 53 25141596480) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 61306605360 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 45 53 25141596480) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 54748577520 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 45 53 25141596480) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 41253292080 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 45 53 25141596480) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (45 * maximumGapScale : ℕ) 21
      (53 * (maximumGapScale / 10) : ℕ) 5819814000 =
      [0, 1862340480, 1862340480, 14433138720, 14433138720, 39109150080, 39109150080, 43765001280, 44696171520, 44696171520, 69837768000, 69837768000, 81011810880, 81477396000, 81477396000, 86598832320, 87995587680, 87995587680, 93582609120, 100566385920, 100566385920] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 45 53 5819814000 = 25141596480 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 45 53 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 45 53 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 45 53 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 45 53 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 45 53 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 45 53 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 45 53 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 45 53 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 45 53 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 45 53 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 45 53 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 45 53 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 45 53 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 45 53 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 45 53 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 45 53 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 45 53 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 45 53 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 45 53 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 45 53 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 45 53 20 phases = true := by
  decide +kernel

theorem exactSample_45_53 :
    ramseyMaxGap ((45 : ℕ) : ℝ) 21 (((53 : ℕ) : ℝ)/10) =
      ((25141596480 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 45 53 (by decide) 25141596480 5819814000 phases ?_ phasesBound witnessGap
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
