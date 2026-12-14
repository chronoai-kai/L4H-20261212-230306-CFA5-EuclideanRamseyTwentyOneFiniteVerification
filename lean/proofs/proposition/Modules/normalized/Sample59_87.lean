import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 1188467280 (.node 841634640 (.node 805820400 (.node 116396280 (.leaf 33256080) .empty) (.leaf 814773960)) (.node 964426320 (.leaf 853572720) (.leaf 1163962800))) (.node 1991669680 (.node 1707145440 (.node 1422621200 (.leaf 1296987120) .empty) (.leaf 1968155280)) (.node 2264436720 (.leaf 2153331180) (.leaf 2560718160))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 59 87 30429313200) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 3647083440 (.node 3108465360 (.node 2889366480 (.node 2779817040 (.leaf 2599516920) .empty) (.leaf 2998915920)) (.node 3229996770 (.leaf 3192583680) (.leaf 3491888400))) (.node 4306662360 (.node 3957473520 (.leaf 3824449200) (.leaf 4190266080)) (.node 4456314720 (.leaf 4351430160) (.leaf 4568553990))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 59 87 30429313200) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 2596532400 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 59 87 30429313200) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 5608184400 (.node 5311902960 (.node 5088180240 (.node 5043838800 (.leaf 4888643760) .empty) (.leaf 5199033840)) (.node 5550264720 (.leaf 5354228880) (.leaf 5587021440))) (.node 6106327920 (.node 5720045760 (.leaf 5645219580) (.leaf 6091405320)) (.node 6285399120 (.leaf 6130204080) (.leaf 6351911280))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 59 87 30429313200) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 14750583120 (.node 14266858320 (.node 14045151120 (.node 6983776800 (.leaf 6699252560) .empty) (.leaf 14200346160)) (.node 14491336860 (.leaf 14454301680) (.leaf 14614199600))) (.node 15530589360 (.node 15046864560 (.leaf 14916630960) (.leaf 15198028560)) (.node 15597101520 (.leaf 15568002450) (.leaf 15646110480))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 59 87 30429313200) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 6440594160 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 59 87 30429313200) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 4629985360 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 59 87 30429313200) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 17226649440 (.node 16683466800 (.node 16644668040 (.node 16114418320 (.leaf 15829894080) .empty) (.leaf 16671528720)) (.node 16967991040 (.leaf 16794320400) (.leaf 16993856880))) (.node 17925027120 (.node 17798049360 (.node 17537039520 (.leaf 17252515280) .empty) (.leaf 17821563760)) (.node 18058051440 (.leaf 17983225260) (.leaf 18080222160))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 59 87 30429313200) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 19321782480 (.node 18938359440 (.node 18429411000 (.node 18426426480 (.leaf 18390612240) .empty) (.leaf 18623404800)) (.node 19157458320 (.leaf 19047908880) (.leaf 19267007760))) (.node 20007907920 (.node 19654343280 (.leaf 19476977520) (.leaf 19890830960)) (.node 20181324240 (.leaf 20020160160) (.leaf 20214153960))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 59 87 30429313200) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 18094330800 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 59 87 30429313200) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 21391049680 (.node 20918074320 (.node 20718537840 (.node 20660339700 (.leaf 20585513520) .empty) (.leaf 20845515600)) (.node 21106525440 (.leaf 21028927920) (.leaf 21141797040))) (.node 21936222000 (.node 21475113660 (.leaf 21416915520) (.leaf 21737005290)) (.node 21972036240 (.leaf 21960098160) (.leaf 21998896920))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 59 87 30429313200) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 23445536400 (.node 22874932080 (.node 22529146640 (.node 22244622400 (.leaf 22181805360) .empty) (.leaf 22813670880)) (.node 23098195120 (.leaf 23046463440) (.leaf 23356853520))) (.node 23706042360 (.node 23667243600 (.leaf 23512048560) (.leaf 23691119760)) (.node 23892981840 (.leaf 23726934000) (.leaf 24077401920))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 59 87 30429313200) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 22115293200 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 59 87 30429313200) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 20398448070 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 59 87 30429313200) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 15752296560 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 59 87 30429313200) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 25481831760 (.node 24598413840 (.node 24443218800 (.node 24210426240 (.leaf 24189263280) .empty) (.leaf 24485544720)) (.node 24753608880 (.leaf 24709267440) (.leaf 25341132960))) (.node 26383156800 (.node 25972998480 (.node 25839974160 (.leaf 25490785320) .empty) (.leaf 26305559280)) (.node 26604864000 (.leaf 26567450910) (.leaf 26667681040))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 59 87 30429313200) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 27644116500 (.node 27346278960 (.node 27127180080 (.node 27017630640 (.leaf 26940448080) .empty) (.leaf 27236729520)) (.node 27533010960 (.leaf 27521253760) (.leaf 27585918360))) (.node 28090302240 (.node 27868595040 (.leaf 27805778000) (.leaf 27906008130)) (.node 28374826480 (.leaf 28167899760) (.leaf 28500460560))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 59 87 30429313200) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 26829342540 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 59 87 30429313200) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 30284195760 (.node 29764191600 (.node 28991627280 (.node 28982673720 (.leaf 28943874960) .empty) (.leaf 29132326080)) (.node 30030240240 (.leaf 29875045200) (.leaf 30103753680))) (.node 30746525040 (.node 30396057120 (.leaf 30321230940) (.leaf 30580477200)) (.node 30806215440 (.leaf 30767416680) (.leaf 30961410480))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 59 87 30429313200) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 32474562120 (.node 31944312400 (.node 31426995600 (.node 31375263920 (.leaf 31116605520) .empty) (.leaf 31659788160)) (.node 32291653680 (.leaf 32228836640) (.leaf 32358165840))) (.node 32624214480 (.node 32513360880 (.leaf 32501422800) (.leaf 32537237040)) (.node 32823750960 (.leaf 32736453750) (.leaf 33056543520))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 59 87 30429313200) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 31027922640 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 59 87 30429313200) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 28633484880 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 59 87 30429313200) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 34220506320 (.node 33754921200 (.node 33555384720 (.node 33366933600 (.leaf 33331662000) .empty) (.leaf 33627943440)) (.node 33887945520 (.leaf 33813119340) (.leaf 33910116240))) (.node 34453298880 (.node 34259305080 (.leaf 34256320560) (.leaf 34292134800)) (.node 34819115760 (.leaf 34465551120) (.leaf 34996481520))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 59 87 30429313200) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 36379128240 (.node 35850054240 (.node 35316000720 (.node 35206451280 (.leaf 35151676560) .empty) (.leaf 35425550160)) (.node 36047032560 (.leaf 36044048040) (.leaf 36082846800))) (.node 36548431920 (.node 36415407600 (.leaf 36393236880) (.leaf 36490233780)) (.node 36675409680 (.leaf 36651895280) (.leaf 36936419520))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 59 87 30429313200) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 35096901840 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 59 87 30429313200) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 37801930320 (.node 37505468000 (.node 37332575280 (.node 37246809600 (.leaf 37220943760) .empty) (.leaf 37479602160)) (.node 37679138640 (.leaf 37566899370) (.leaf 37789992240))) (.node 38359040720 (.node 37945187280 (.leaf 37828791000) (.leaf 38011699440)) (.node 38721162480 (.leaf 38643564960) (.leaf 38876357520))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 59 87 30429313200) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 40019157360 (.node 39556828080 (.node 39426594480 (.node 39275430480 (.leaf 38942869680) .empty) (.leaf 39535936440)) (.node 39859259440 (.leaf 39722875920) (.leaf 39982122180))) (.node 40539161520 (.node 40273112880 (.leaf 40206600720) (.leaf 40428307920)) (.node 41320679400 (.leaf 41311725840) (.leaf 41359478160))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 59 87 30429313200) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 38905456590 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 59 87 30429313200) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 36971691120 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 59 87 30429313200) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 33082409360 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 59 87 30429313200) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 24152228100 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 59 87 30429313200) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 42782099360 (.node 42434758080 (.node 41928526640 (.node 41802892560 (.leaf 41694372720) .empty) (.leaf 42213050880)) (.node 42659236620 (.leaf 42497575120) (.leaf 42770342160))) (.node 43285722480 (.node 43105422360 (.node 43102437840 (.leaf 43066623600) .empty) (.leaf 43176173040)) (.node 43504821360 (.leaf 43395271920) (.leaf 43635672080))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 59 87 30429313200) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 44812567800 (.node 44330354640 (.node 43997793840 (.node 43920196320 (.leaf 43735902210) .empty) (.leaf 44152988880)) (.node 44561396880 (.leaf 44463378960) (.leaf 44696171520))) (.node 45074459430 (.node 44857335600 (.leaf 44821521360) (.leaf 44962220160)) (.node 45394549200 (.leaf 45135890800) (.leaf 45549744240))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 59 87 30429313200) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 43698489120 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 59 87 30429313200) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 46612233360 (.node 46114089840 (.node 45860134320 (.node 45817808400 (.leaf 45704939280) .empty) (.leaf 46092926880)) (.node 46225951200 (.leaf 46151125020) (.leaf 46597310760))) (.node 46946499600 (.node 46791304560 (.leaf 46636109520) (.leaf 46857816720)) (.node 47489682240 (.leaf 47205158000) (.leaf 47774206480))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 59 87 30429313200) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 48923194320 (.node 48753413280 (.node 48367131120 (.node 48343254960 (.leaf 48188059920) .empty) (.leaf 48382053720)) (.node 48865274640 (.leaf 48828239460) (.leaf 48886437600))) (.node 49429620240 (.node 49274425200 (.leaf 49161556080) (.leaf 49385278800)) (.node 49584815280 (.leaf 49457837520) (.leaf 49904905050))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 59 87 30429313200) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 48121547760 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 59 87 30429313200) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 45594085680 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 59 87 30429313200) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 51255444240 (.node 50515985520 (.node 50283192960 (.node 50166796680 (.leaf 50122028880) .empty) (.leaf 50412522160)) (.node 50826375600 (.leaf 50649009840) (.leaf 50981570640))) (.node 51790218480 (.node 51584092560 (.node 51474543120 (.leaf 51364993680) .empty) (.leaf 51679948320)) (.node 51876926640 (.leaf 51873942120) (.leaf 51912740880))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 59 87 30429313200) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 53309496240 (.node 52505303760 (.node 52320127860 (.node 52245301680 (.leaf 52223130960) .empty) (.leaf 52481789360)) (.node 53050837840 (.leaf 52766313600) (.leaf 53176471920))) (.node 53658685080 (.node 53619886320 (.leaf 53509032720) (.leaf 53631824400)) (.node 54440202960 (.leaf 53667638640) (.leaf 54473459040))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 59 87 30429313200) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 52209022320 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 59 87 30429313200) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 55422536400 (.node 55055440440 (.node 54772763760 (.node 54735350670 (.leaf 54706251600) .empty) (.leaf 54997242300)) (.node 55256488560 (.leaf 55120105040) (.leaf 55386722160))) (.node 56073907890 (.node 55812016260 (.leaf 55552770000) (.leaf 56036494800)) (.node 56152015920 (.leaf 56103006960) (.leaf 56258202000))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 59 87 30429313200) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 58303954800 (.node 57499762320 (.node 57189372240 (.node 57177434160 (.leaf 57150573480) .empty) (.leaf 57300225840)) (.node 57758420720 (.leaf 57632786640) (.leaf 58042944960))) (.node 58563956880 (.node 58430932560 (.leaf 58327469200) (.leaf 58489130700)) (.node 58600236240 (.leaf 58586127600) (.leaf 58896517680))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 59 87 30429313200) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 56335799520 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 59 87 30429313200) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 54551056560 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 59 87 30429313200) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 50017144320 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 59 87 30429313200) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 59982882960 (.node 59444264880 (.node 59129310240 (.node 59019040080 (.leaf 58935316440) .empty) (.leaf 59334715440)) (.node 59663363760 (.leaf 59553814320) (.leaf 59827687920))) (.node 60642461880 (.node 60396736400 (.node 60293273040 (.leaf 60160248720) .empty) (.leaf 60526065600)) (.node 60904353510 (.leaf 60687229680) (.leaf 61166245140))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 59 87 30429313200) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 61943983920 (.node 61612430880 (.node 61423979760 (.node 61379638320 (.leaf 61351421040) .empty) (.leaf 61534833360)) (.node 61896955120 (.leaf 61647702480) (.leaf 61922820960))) (.node 62427204840 (.node 62055845280 (.leaf 61981019100) (.leaf 62242910730)) (.node 62466003600 (.leaf 62442127440) (.leaf 62621198640))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 59 87 30429313200) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 61224443280 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 59 87 30429313200) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 64017954000 (.node 63552368880 (.node 63319576320 (.node 63035052080 (.leaf 62750527840) .empty) (.leaf 63380837520)) (.node 63862758960 (.leaf 63604100560) (.leaf 63951441840))) (.node 64232839440 (.node 64197025200 (.leaf 64173149040) (.leaf 64211947800)) (.node 64583307360 (.leaf 64398887280) (.leaf 64658133540))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 59 87 30429313200) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 65847038400 (.node 65215172880 (.node 64991450160 (.node 64949124240 (.leaf 64716331680) .empty) (.leaf 65104319280)) (.node 65414709360 (.leaf 65259514320) (.leaf 65673367760))) (.node 66247861680 (.node 65987737200 (.leaf 65951922960) (.leaf 65996690760)) (.node 66478903920 (.leaf 66345879600) (.leaf 66811464720))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 59 87 30429313200) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 64695168720 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 59 87 30429313200) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 62687710800 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 59 87 30429313200) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 68038916400 (.node 67523536080 (.node 67173586480 (.node 67110769440 (.leaf 67073356350) .empty) (.leaf 67413986640)) (.node 67742634960 (.leaf 67633085520) (.leaf 68027159200))) (.node 68596207680 (.node 68311683440 (.leaf 68150021940) (.leaf 68374500480)) (.node 68880731920 (.leaf 68790201480) (.leaf 69006366000))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 59 87 30429313200) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 70790101200 (.node 70270097040 (.node 69497532720 (.node 69488579160 (.leaf 69449780400) .empty) (.leaf 69638231520)) (.node 70536145680 (.leaf 70380950640) (.leaf 70609659120))) (.node 71273322120 (.node 71086382640 (.leaf 70827136380) (.leaf 71252430480)) (.node 71622510960 (.leaf 71533828080) (.leaf 71866388880))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 59 87 30429313200) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 69139390320 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 59 87 30429313200) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 73130119920 (.node 72864071280 (.node 72450217840 (.node 72165693600 (.leaf 71932901040) .empty) (.leaf 72797559120)) (.node 73007328240 (.leaf 72980467560) (.leaf 73019266320))) (.node 73476683280 (.node 73303790560 (.leaf 73242359190) (.leaf 73329656400)) (.node 73588314800 (.leaf 73562448960) (.leaf 73837567440))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 59 87 30429313200) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 74726411760 (.node 74319024780 (.node 74157363280 (.node 74133848880 (.leaf 74061290160) .empty) (.leaf 74260826640)) (.node 74416021680 (.leaf 74393850960) (.leaf 74430130320))) (.node 74959204320 (.node 74765210520 (.leaf 74762226000) (.leaf 74798040240)) (.node 75602807280 (.leaf 75493257840) (.leaf 75657582000))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 59 87 30429313200) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 73872839040 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 59 87 30429313200) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 71903801970 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 59 87 30429313200) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 66889062240 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 59 87 30429313200) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 58932331920 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 59 87 30429313200) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 41669868240 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 59 87 30429313200) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (59 * maximumGapScale : ℕ) 21
      (87 * (maximumGapScale / 10) : ℕ) 25341132960 =
      [0, 5653533600, 7482618000, 11905676640, 16395247440, 17592466320, 34087482000, 36016334640, 41038002720, 44895708000, 53708569200, 54307178640, 56202775200, 66345879600, 70768938240, 75823862400, 80280177120, 91753524720, 93549353040, 123978666240, 123978666240] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 59 87 25341132960 = 30429313200 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 59 87 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 59 87 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 59 87 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 59 87 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 59 87 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 59 87 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 59 87 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 59 87 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 59 87 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 59 87 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 59 87 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 59 87 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 59 87 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 59 87 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 59 87 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 59 87 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 59 87 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 59 87 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 59 87 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 59 87 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 59 87 20 phases = true := by
  decide +kernel

theorem exactSample_59_87 :
    ramseyMaxGap ((59 : ℕ) : ℝ) 21 (((87 : ℕ) : ℝ)/10) =
      ((30429313200 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 59 87 (by decide) 30429313200 25341132960 phases ?_ phasesBound witnessGap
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
