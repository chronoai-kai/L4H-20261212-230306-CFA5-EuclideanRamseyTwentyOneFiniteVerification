import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 780539760 (.node 359770320 (.node 266048640 (.node 232792560 (.leaf 17907120) .empty) (.leaf 332560800)) (.node 399072960 (.leaf 387987600) (.leaf 465585120))) (.node 1060499440 (.node 1008767760 (.leaf 931170240) (.leaf 1034633600)) (.node 1218737520 (.leaf 1199777040) (.leaf 1319157840))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 38 61 20485745280) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 2146864720 (.node 1962108720 (.node 1745944200 (.node 1696060080 (.leaf 1551950400) .empty) (.leaf 1829084400)) (.node 2095133040 (.leaf 1978736760) (.leaf 2120998880))) (.node 2560718160 (.node 2381646960 (.leaf 2327925600) (.leaf 2405523120)) (.node 2638315680 (.leaf 2603044080) (.leaf 2735312580))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 38 61 20485745280) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1474352880 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 38 61 20485745280) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 3491888400 (.node 3233230000 (.node 3163240080 (.node 3110955120 (.leaf 3026303280) .empty) (.leaf 3181498320)) (.node 3392120160 (.leaf 3259095840) (.leaf 3458632320))) (.node 3601437840 (.node 3563516880 (.leaf 3525144480) (.leaf 3591656640)) (.node 3647083440 (.leaf 3618866160) (.leaf 3724680960))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 38 61 20485745280) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 4578253680 (.node 4319595280 (.node 4248464220 (.leaf 4190266080) (.leaf 4267863600)) (.node 4423058640 (.leaf 4345461120) (.leaf 4458872880))) (.node 4745386800 (.node 4655851200 (.leaf 4634688240) (.leaf 4733448720)) (.node 4888643760 (.leaf 4862777920) (.leaf 4955155920))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 38 61 20485745280) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 4126777200 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 38 61 20485745280) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 2793510720 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 38 61 20485745280) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 5664618960 (.node 5354228880 (.node 5221204560 (.node 5199033840 (.leaf 5088180240) .empty) (.leaf 5237832600)) (.node 5431826400 (.leaf 5405960560) (.leaf 5640742800))) (.node 5984138160 (.node 5927256720 (.leaf 5819814000) (.leaf 5949143200)) (.node 6285399120 (.leaf 6052606560) (.leaf 6370050960))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 38 61 20485745280) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 6877962000 (.node 6651216000 (.node 6518191680 (.leaf 6492325840) (.leaf 6584703840)) (.node 6750984240 (.leaf 6717728160) (.leaf 6822612720))) (.node 7449361920 (.node 7371764400 (.leaf 7035508480) (.leaf 7385873040)) (.node 7578691120 (.leaf 7507560060) (.leaf 7604556960))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 38 61 20485745280) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 6422335920 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 38 61 20485745280) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 8366838480 (.node 8081227440 (.node 8004482640 (.node 7914947040 (.leaf 7893784080) .empty) (.leaf 8031343320)) (.node 8264135880 (.leaf 8214251760) (.leaf 8347276080))) (.node 8665056400 (.node 8401695120 (.leaf 8380532160) (.leaf 8458129680)) (.node 8805036240 (.leaf 8690922240) (.leaf 9020711700))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 38 61 20485745280) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 9843799680 (.node 9710775360 (.node 9311702400 (.leaf 9186352560) (.leaf 9544494960)) (.node 9777287520 (.leaf 9751421680) (.leaf 9803153360))) (.node 10533863340 (.node 10010080080 (.leaf 9910311840) (.leaf 10368222480)) (.node 10644968880 (.leaf 10630860240) (.leaf 10837786960))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 38 61 20485745280) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 9078909840 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 38 61 20485745280) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 7837349520 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 38 61 20485745280) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 5005040040 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 38 61 20485745280) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 11340323280 (.node 11187736560 (.node 11152879920 (.node 11096445360 (.leaf 10889518640) .empty) (.leaf 11174042880)) (.node 11263578480 (.leaf 11207298960) (.leaf 11290439160))) (.node 11606371920 (.node 11523231720 (.leaf 11473347600) (.leaf 11550092400)) (.node 11639628000 (.leaf 11625934320) (.leaf 11660790960))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 38 61 20485745280) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 12803590800 (.node 12338005680 (.node 12168702000 (.node 11975883920 (.leaf 11950018080) .empty) (.leaf 12182810640)) (.node 12676613040 (.leaf 12445448400) (.leaf 12731962320))) (.node 13062249200 (.node 12969871200 (.leaf 12903359040) (.leaf 13036383360)) (.node 13501968480 (.leaf 13269175920) (.leaf 13570436880))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 38 61 20485745280) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 11924152240 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 38 61 20485745280) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 14355541200 (.node 14122748640 (.node 13889956080 (.node 13792959180 (.leaf 13734761040) .empty) (.leaf 14008634640)) (.node 14200346160 (.leaf 14148614480) (.leaf 14333370480))) (.node 14599419120 (.node 14466394800 (.leaf 14411975760) (.leaf 14549535000)) (.node 14732443440 (.leaf 14691797120) (.leaf 14809188240))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 38 61 20485745280) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 15441906480 (.node 15234979760 (.node 14976321360 (.leaf 14919886800) (.leaf 15209113920)) (.node 15364308960 (.leaf 15306110820) (.leaf 15427797840))) (.node 15991058160 (.node 15829894080 (.leaf 15778162400) (.leaf 15935708880)) (.node 16062686640 (.leaf 16029430560) (.leaf 16095942720))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 38 61 20485745280) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 14898723840 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 38 61 20485745280) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 13627318320 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 38 61 20485745280) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 16829532720 (.node 16391334960 (.node 16321345040 (.node 16295479200 (.leaf 16228967040) .empty) (.leaf 16373076720)) (.node 16528271760 (.leaf 16443619920) (.leaf 16761064320))) (.node 17172928080 (.node 16993856880 (.leaf 16864527680) (.leaf 17149051920)) (.node 17381844480 (.leaf 17226649440) (.leaf 17407710320))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 38 61 20485745280) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 18080222160 (.node 17808630840 (.node 17592466320 (.leaf 17575838280) (.leaf 17725490640)) (.node 18002624640 (.leaf 17858514960) (.leaf 18068284080))) (.node 18390612240 (.node 18235417200 (.leaf 18157819680) (.leaf 18354798000)) (.node 18494075600 (.leaf 18468209760) (.leaf 18545807280))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 38 61 20485745280) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 17459442000 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 38 61 20485745280) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 19222014240 (.node 19088989920 (.node 18774035280 (.node 18686893680 (.leaf 18623404800) .empty) (.leaf 18856197360)) (.node 19194804720 (.leaf 19166587440) (.leaf 19212233040))) (.node 19355038560 (.node 19288526400 (.leaf 19250154000) (.leaf 19321782480)) (.node 19554575040 (.leaf 19536667920) (.leaf 19580440880))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 38 61 20485745280) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 20252952720 (.node 20020160160 (.node 19702715760 (.leaf 19632172560) (.leaf 19787367600)) (.node 20175355200 (.leaf 20078358300) (.leaf 20210626800))) (.node 20666806160 (.node 20432023920 (.leaf 20408147760) (.leaf 20485745280)) (.node 20718537840 (.leaf 20692672000) (.leaf 20834934120))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 38 61 20485745280) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 19606306720 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 38 61 20485745280) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 18565206660 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 38 61 20485745280) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 16162454880 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 38 61 20485745280) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 10863652800 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 38 61 20485745280) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 21613893840 (.node 21339318000 (.node 21184122960 (.node 21067726680 (.leaf 20984586480) .empty) (.leaf 21261720480)) (.node 21591509940 (.leaf 21494513040) (.leaf 21594933360))) (.node 21882500640 (.node 21779037280 (.leaf 21753171440) (.leaf 21804903120)) (.node 22348085760 (.leaf 22033131120) (.leaf 22414597920))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 38 61 20485745280) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 23434451040 (.node 22795763760 (.node 22547622240 (.node 22481110080 (.leaf 22453900560) .empty) (.leaf 22580878320)) (.node 22961811600 (.leaf 22891268400) (.leaf 23046463440))) (.node 23844609360 (.node 23512048560 (.leaf 23469722640) (.leaf 23744841120)) (.node 23977633680 (.leaf 23861237400) (.leaf 24094029960))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 38 61 20485745280) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 22425683280 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 38 61 20485745280) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 25063998960 (.node 24485544720 (.node 24415831440 (.node 24243682320 (.leaf 24210426240) .empty) (.leaf 24443218800)) (.node 24850605780 (.leaf 24520816320) (.leaf 24872989680))) (.node 25540669440 (.node 25159503600 (.leaf 25141596480) (.leaf 25374389040)) (.node 51240229040 (.leaf 25607181600) (.leaf 51266094880))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 38 61 20485745280) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 52067935920 (.node 51738146460 (.node 51447155760 (.leaf 51362503920) (.leaf 51679948320)) (.node 51870414960 (.leaf 51835143360) (.leaf 51912740880))) (.node 52261929720 (.node 52145533440 (.leaf 52091812080) (.leaf 52245301680)) (.node 52494722280 (.leaf 52378326000) (.leaf 52511350320))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 38 61 20485745280) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 51291960720 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 38 61 20485745280) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 24110658000 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 38 61 20485745280) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 53464691280 (.node 52921508640 (.node 52843911120 (.node 52816523760 (.leaf 52644374640) .empty) (.leaf 52886237040)) (.node 53254721520 (.leaf 53251298100) (.leaf 53273682000))) (.node 53941361760 (.node 53560195920 (.leaf 53542288800) (.leaf 53775081360)) (.node 54074386080 (.leaf 54007873920) (.leaf 54140898240))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 38 61 20485745280) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 55199224080 (.node 54764449740 (.node 54551056560 (.leaf 54455551920) (.leaf 54621599760)) (.node 55129510800 (.leaf 55094239200) (.leaf 55171836720))) (.node 55637421840 (.node 55504397520 (.leaf 55404629280) (.leaf 55521025560)) (.node 55770446160 (.leaf 55753818120) (.leaf 55870214400))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 38 61 20485745280) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 54240666480 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 38 61 20485745280) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 57200457600 (.node 56723787120 (.node 56568592080 (.node 56180604480 (.leaf 56145332880) .empty) (.leaf 56653243920)) (.node 57034177200 (.leaf 56819291760) (.leaf 57133945440))) (.node 58001161680 (.node 57732554880 (.leaf 57266969760) (.leaf 57810152400)) (.node 58023545580 (.leaf 58020122160) (.leaf 58120542480))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 38 61 20485745280) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 58948249360 (.node 58763493360 (.node 58458319920 (.leaf 58353335040) (.leaf 58630469040)) (.node 58896517680 (.leaf 58780121400) (.leaf 58922383520))) (.node 59362102800 (.node 59183031600 (.leaf 59129310240) (.leaf 59206907760)) (.node 59439700320 (.leaf 59404428720) (.leaf 59536697220))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 38 61 20485745280) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 58275737520 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 38 61 20485745280) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 56103006960 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 38 61 20485745280) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 52611118560 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 38 61 20485745280) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 60293273040 (.node 60034614640 (.node 59982882960 (.node 59912339760 (.leaf 59827687920) .empty) (.leaf 60008748800)) (.node 60078387600 (.leaf 60060480480) (.leaf 60260016960))) (.node 60402822480 (.node 60364901520 (.leaf 60326529120) (.leaf 60393041280)) (.node 60448468080 (.leaf 60420250800) (.leaf 60459553440))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 38 61 20485745280) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 61379638320 (.node 61069248240 (.node 60928161840 (.node 60841020240 (.leaf 60758858160) .empty) (.leaf 60991650720)) (.node 61120979920 (.leaf 61095114080) (.leaf 61260257520))) (.node 61756540560 (.node 61534833360 (.leaf 61457235840) (.leaf 61612430880)) (.node 61889564880 (.leaf 61806424680) (.leaf 62022589200))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 38 61 20485745280) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 60526065600 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 38 61 20485745280) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 62698796160 (.node 62442127440 (.node 62233211040 (.node 62207345200 (.leaf 62155613520) .empty) (.leaf 62388406080)) (.node 62621198640 (.leaf 62466003600) (.leaf 62663524560))) (.node 63171435600 (.node 62853991200 (.leaf 62795793060) (.leaf 63086783760)) (.node 63241978800 (.leaf 63223720560) (.leaf 63293710480))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 38 61 20485745280) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 63707563920 (.node 63585624960 (.node 63519112800 (.leaf 63452600640) (.leaf 63552368880)) (.node 63661918320 (.leaf 63623997360) (.leaf 63679346640))) (.node 64187257680 (.node 63836893120 (.leaf 63785161440) (.leaf 64173149040)) (.node 64308944700 (.leaf 64250746560) (.leaf 64328344080))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 38 61 20485745280) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 63319576320 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 38 61 20485745280) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 62039217240 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 38 61 20485745280) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 65015636400 (.node 64805867280 (.node 64695168720 (.node 64638734160 (.leaf 64405941600) .empty) (.leaf 64716331680)) (.node 64923258400 (.leaf 64882612080) (.leaf 64949124240))) (.node 65281685040 (.node 65148660720 (.leaf 65065520520) (.leaf 65259514320)) (.node 65414709360 (.leaf 65298313080) (.leaf 65466441040))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 38 61 20485745280) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 66044618640 (.node 65822096340 (.node 65701223280 (.leaf 65606420880) (.leaf 65725099440)) (.node 65987737200 (.leaf 65880294480) (.leaf 66009623680))) (.node 66578672160 (.node 66345879600 (.leaf 66113087040) (.leaf 66552806320)) (.node 66711696480 (.leaf 66645184320) (.leaf 66778208640))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 38 61 20485745280) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 65492306880 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 38 61 20485745280) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 67975427520 (.node 67446353520 (.node 67169607120 (.node 66938442480 (.leaf 66883093200) .empty) (.leaf 67432244880)) (.node 67665037440 (.leaf 67639171600) (.leaf 67954264560))) (.node 68274732240 (.node 68091823800 (.leaf 68064963120) (.leaf 68141707920)) (.node 68407756560 (.leaf 68324616360) (.leaf 68427318960))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 38 61 20485745280) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 69081192180 (.node 68751402720 (.node 68518610160 (.leaf 68462175600) (.leaf 68725536880)) (.node 68865516720 (.leaf 68777268560) (.leaf 68970086640))) (.node 69604975440 (.node 69246833040 (.leaf 69139390320) (.leaf 69372182880)) (.node 69811902160 (.leaf 69771255840) (.leaf 69837768000))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 38 61 20485745280) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 68441012640 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 38 61 20485745280) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 66811464720 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 38 61 20485745280) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 64380075760 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 38 61 20485745280) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 59594895360 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 38 61 20485745280) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 20851562160 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 38 61 20485745280) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (38 * maximumGapScale : ℕ) 21
      (61 * (maximumGapScale / 10) : ℕ) 53542288800 =
      [0, 232792560, 931170240, 5587021440, 8380532160, 13036383360, 19554575040, 20718537840, 28167899760, 48653645040, 48653645040, 52145533440, 54939044160, 60526065600, 65414709360, 71001730800, 78218300160, 79149470400, 79382262960, 81244603440, 84969284400] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 38 61 53542288800 = 20485745280 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 38 61 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 38 61 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 38 61 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 38 61 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 38 61 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 38 61 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 38 61 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 38 61 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 38 61 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 38 61 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 38 61 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 38 61 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 38 61 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 38 61 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 38 61 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 38 61 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 38 61 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 38 61 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 38 61 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 38 61 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 38 61 20 phases = true := by
  decide +kernel

theorem exactSample_38_61 :
    ramseyMaxGap ((38 : ℕ) : ℝ) 21 (((61 : ℕ) : ℝ)/10) =
      ((20485745280 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 38 61 (by decide) 20485745280 53542288800 phases ?_ phasesBound witnessGap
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
