import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 698377680 (.node 196978320 (.node 116396280 (.node 41081040 (.leaf 33256080) .empty) (.leaf 174594420)) (.node 349188840 (.leaf 232792560) (.leaf 465585120))) (.node 1076665590 (.node 931170240 (.leaf 867681360) (.leaf 1008767760)) (.node 1396755360 (.leaf 1163962800) (.leaf 1460244240))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 57 91 29797447680) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 2294669520 (.node 2052807120 (.node 1978736760 (.leaf 1756525680) (.leaf 2017535520)) (.node 2153331180 (.leaf 2095133040) (.leaf 2261413440))) (.node 2871108240 (.node 2703975120 (.leaf 2560718160) (.leaf 2826766800)) (.node 3358864080 (.leaf 3026303280) (.leaf 3382338960))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 57 91 29797447680) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1629547920 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 57 91 29797447680) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 4505220720 (.node 3957473520 (.node 3841077240 (.node 3782879100 (.leaf 3491888400) .empty) (.leaf 3879876000)) (.node 4423058640 (.leaf 4243987440) (.leaf 4489570800))) (.node 5620277520 (.node 4888643760 (.leaf 4733448720) (.leaf 5587021440)) (.node 5742216480 (.leaf 5703417720) (.leaf 5761615860))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 57 91 29797447680) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 6723596880 (.node 6518191680 (.node 6052606560 (.leaf 5819814000) (.leaf 6285399120)) (.node 6663687030 (.leaf 6595789200) (.leaf 6717728160))) (.node 7324012080 (.node 7047265680 (.leaf 6750984240) (.leaf 7283081520)) (.node 7449361920 (.leaf 7343547120) (.leaf 7565758200))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 57 91 29797447680) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 5783999760 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 57 91 29797447680) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 3392120160 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 57 91 29797447680) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 8467829370 (.node 8147739600 (.node 7848434880 (.node 7846478640 (.leaf 7682154480) .empty) (.leaf 7936110000)) (.node 8413788240 (.leaf 8232391440) (.leaf 8458129680))) (.node 9078909840 (.node 8864024400 (.leaf 8613324720) (.leaf 8945885520)) (.node 9369900540 (.leaf 9311702400) (.leaf 9389299920))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 57 91 29797447680) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 10941250320 (.node 10076592240 (.node 9831008880 (.leaf 9544494960) (.leaf 10010080080)) (.node 10404036720 (.leaf 10320470160) (.leaf 10475665200))) (.node 11251640400 (.node 11187736560 (.leaf 11174042880) (.leaf 11207298960)) (.node 11348637300 (.leaf 11290439160) (.leaf 11371021200))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 57 91 29797447680) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 9428098680 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 57 91 29797447680) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 12870102960 (.node 12182810640 (.node 11739396240 (.leaf 11639628000) (.leaf 11872420560)) (.node 12310618320 (.leaf 12304749600) (.leaf 12338005680))) (.node 13036383360 (.node 12930568560 (.leaf 12911033520) (.leaf 12978185220)) (.node 13152779640 (.leaf 13113980880) (.leaf 13226850000))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 57 91 29797447680) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 14200346160 (.node 13819412880 (.node 13523131440 (.leaf 13402200240) (.leaf 13734761040)) (.node 14054850810 (.leaf 14045151120) (.leaf 14115694320))) (.node 14665931280 (.node 14528994480 (.leaf 14451045840) (.leaf 14532906960)) (.node 14898723840 (.leaf 14782327560) (.leaf 14956921980))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 57 91 29797447680) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 13269175920 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 57 91 29797447680) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 11406835440 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 57 91 29797447680) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 7639828560 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 57 91 29797447680) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 16195710960 (.node 15858993150 (.node 15663613680 (.node 15651876240 (.leaf 15131516400) .empty) (.leaf 15752296560)) (.node 15991058160 (.leaf 15907491600) (.leaf 16062686640))) (.node 17226649440 (.node 16761064320 (.leaf 16528271760) (.leaf 16993856880)) (.node 17459442000 (.leaf 17326417680) (.leaf 17531070480))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 57 91 29797447680) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 18739801080 (.node 17891771040 (.node 17769832080 (.leaf 17663135490) (.leaf 17858514960)) (.node 18565206660 (.leaf 18390612240) (.leaf 18623404800))) (.node 19071082800 (.node 18989221680 (.leaf 18856197360) (.leaf 18993134160)) (.node 19321782480 (.leaf 19110152880) (.leaf 19406434320))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 57 91 29797447680) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 17614637040 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 57 91 29797447680) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 20252952720 (.node 19998997200 (.node 19702715760 (.leaf 19632172560) (.leaf 19787367600)) (.node 20116015920 (.leaf 20038067280) (.leaf 20119928400))) (.node 20543943420 (.node 20369349000 (.leaf 20295278640) (.leaf 20485745280)) (.node 20834934120 (.leaf 20611095120) (.leaf 21217379040))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 57 91 29797447680) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 22231689480 (.node 21649708080 (.node 21494513040 (.leaf 21339318000) (.leaf 21578079600)) (.node 21882500640 (.leaf 21782732400) (.leaf 22115293200))) (.node 22580878320 (.node 22334392080 (.leaf 22314829680) (.leaf 22348085760)) (.node 23118091920 (.leaf 23046463440) (.leaf 23201658480))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 57 91 29797447680) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 21250635120 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 57 91 29797447680) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 19476977520 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 57 91 29797447680) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 24443218800 (.node 24094029960 (.node 23512048560 (.node 23457273840 (.leaf 23445536400) .empty) (.leaf 23977633680)) (.node 24152228100 (.leaf 24132828720) (.leaf 24210426240))) (.node 24993455760 (.node 24658104240 (.leaf 24576243120) (.leaf 24908803920)) (.node 25063998960 (.leaf 25054299270) (.leaf 25289737200))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 57 91 29797447680) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 26178581520 (.node 25882300080 (.node 25706949840 (.leaf 25673693760) (.leaf 25839974160)) (.node 25995169200 (.leaf 25956370440) (.leaf 26072766720))) (.node 26798531760 (.node 26239047120 (.leaf 26198116560) (.leaf 26771144400)) (.node 26926339440 (.leaf 26804400480) (.leaf 27003936960))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 57 91 29797447680) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 25586018640 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 57 91 29797447680) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 27901851120 (.node 27738128880 (.node 27469522080 (.leaf 27369753840) (.leaf 27702314640)) (.node 27818710920 (.leaf 27760512780) (.leaf 27857509680))) (.node 28633484880 (.node 27935107200 (.leaf 27921413520) (.leaf 28167899760)) (.node 29032557840 (.leaf 28788679920) (.leaf 29099070000))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 57 91 29797447680) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 30245125680 (.node 29797447680 (.node 29681051400 (.leaf 29564655120) (.leaf 29739249540)) (.node 30139789680 (.leaf 30030240240) (.leaf 30163264560))) (.node 30695361840 (.node 30641320710 (.leaf 30495825360) (.leaf 30651020400)) (.node 30961410480 (.leaf 30818153520) (.leaf 31173040080))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 57 91 29797447680) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 29278141200 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 57 91 29797447680) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 27236729520 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 57 91 29797447680) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 23250156930 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 57 91 29797447680) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 15015120120 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 57 91 29797447680) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 31826068560 (.node 31543391880 (.node 31469321520 (.node 31426995600 (.leaf 31262671440) .empty) (.leaf 31504593120)) (.node 31765602960 (.leaf 31659788160) (.leaf 31785138000))) (.node 32513360880 (.node 32358165840 (.leaf 32061884400) (.leaf 32445463050)) (.node 32823750960 (.leaf 32590958400) (.leaf 33056543520))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 57 91 29797447680) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 34220506320 (.node 33405732360 (.node 33347534220 (.leaf 33325150320) (.leaf 33366933600)) (.node 33522128640 (.leaf 33488872560) (.leaf 34104110040))) (.node 34619579280 (.node 34375701360 (.leaf 34249605390) (.leaf 34603929360)) (.node 34865162640 (.leaf 34686091440) (.leaf 35151676560))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 57 91 29797447680) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 33289336080 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 57 91 29797447680) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 36282383280 (.node 35717029920 (.node 35326270980 (.leaf 35268072840) (.leaf 35617261680)) (.node 36082846800 (.leaf 35726811120) (.leaf 36238041840))) (.node 36847736640 (.node 36548431920 (.leaf 36405174960) (.leaf 36814480560)) (.node 37014017040 (.leaf 36955818900) (.leaf 37056342960))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 57 91 29797447680) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 38410772400 (.node 37712394720 (.node 37479602160 (.leaf 37352624400) (.leaf 37648905840)) (.node 38177979840 (.leaf 37945187280) (.leaf 38241468720))) (.node 39068069040 (.node 38876357520 (.leaf 38759961240) (.leaf 38934555660)) (.node 39485199600 (.leaf 39075894000) (.leaf 39807527760))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 57 91 29797447680) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 37130413320 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 57 91 29797447680) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 35229274080 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 57 91 29797447680) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 82541590560 (.node 40738698000 (.node 40273112880 (.node 40206600720 (.leaf 40173344640) .empty) (.leaf 40452184080)) (.node 82175773680 (.leaf 81853445520) (.leaf 82204872750))) (.node 83106943920 (.node 82574846640 (.leaf 82559196720) (.leaf 82820430000)) (.node 83672297280 (.leaf 83572529040) (.leaf 84009015090))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 57 91 29797447680) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 85307891760 (.node 84777572880 (.node 84360442320 (.leaf 84237650640) (.leaf 84769747920)) (.node 84969284400 (.leaf 84911086260) (.leaf 85085680680))) (.node 85900454640 (.node 85604173200 (.leaf 85434869520) (.leaf 85667662080)) (.node 86196736080 (.leaf 86133247200) (.leaf 86366039760))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 57 91 29797447680) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 84038114160 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 57 91 29797447680) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 87762795120 (.node 87031161360 (.node 86831624880 (.leaf 86715228600) (.leaf 86889823020)) (.node 87440466960 (.leaf 87180813720) (.leaf 87563258640))) (.node 88693965360 (.node 88228380240 (.leaf 88128612000) (.leaf 88577569080)) (.node 89159550480 (.leaf 88980479280) (.leaf 89226062640))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 57 91 29797447680) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 90478708320 (.node 90323513280 (.node 89596036530 (.leaf 89469940560) (.leaf 89625135600)) (.node 90364594320 (.leaf 90356769360) (.leaf 90439909560))) (.node 90789098400 (.node 90520491600 (.leaf 90498107700) (.leaf 90556305840)) (.node 91254683520 (.leaf 91021890960) (.leaf 91332281040))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 57 91 29797447680) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 89241712560 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 57 91 29797447680) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 86493017520 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 57 91 29797447680) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 39836626830 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 57 91 29797447680) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 92418646320 (.node 92080038960 (.node 92019573360 (.node 91783757520 (.leaf 91487476080) .empty) (.leaf 92060503920)) (.node 92341048800 (.leaf 92302250040) (.leaf 92376320400))) (.node 92884231440 (.node 92584926720 (.leaf 92582970480) (.leaf 92672601840)) (.node 93150280080 (.leaf 93027488400) (.leaf 93194621520))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 57 91 29797447680) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 94203389280 (.node 93815401680 (.node 93705852240 (.leaf 93682377360) (.leaf 93715633440)) (.node 94106392380 (.leaf 94048194240) (.leaf 94164590520))) (.node 94813084080 (.node 94567500720 (.leaf 94280986800) (.leaf 94746571920)) (.node 95212157040 (.leaf 95056962000) (.leaf 95910534720))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 57 91 29797447680) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 93349816560 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 57 91 29797447680) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 96919302480 (.node 96143327280 (.node 96085129140 (.leaf 96026931000) (.leaf 96107513040)) (.node 96608912400 (.leaf 96376119840) (.leaf 96841704960))) (.node 97074497520 (.node 97041241440 (.leaf 96987200310) (.leaf 97047110160)) (.node 97606594800 (.leaf 97370778960) (.leaf 97647525360))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 57 91 29797447680) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 98171948160 (.node 97963341840 (.node 97850472720 (.leaf 97772875200) (.leaf 97889271480)) (.node 98138692080 (.leaf 98005667760) (.leaf 98169991920))) (.node 98781642960 (.node 98471252880 (.leaf 98259623280) (.leaf 98555904720)) (.node 98936838000 (.leaf 98791342650) (.leaf 99187537680))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 57 91 29797447680) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 97667060400 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 57 91 29797447680) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 95943790800 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 57 91 29797447680) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 100400105520 (.node 99751611960 (.node 99693413820 (.node 99635215680 (.leaf 99402423120) .empty) (.leaf 99712813200)) (.node 100333593360 (.leaf 99868008240) (.leaf 100388368080))) (.node 100727550000 (.node 100595484990 (.leaf 100449989640) (.leaf 100643983440)) (.node 101264763600 (.leaf 100799178480) (.leaf 101497556160))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 57 91 29797447680) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 102062909520 (.node 101672150580 (.node 101575153680 (.leaf 101530812240) (.leaf 101613952440)) (.node 101730348720 (.leaf 101694534480) (.leaf 101963141280))) (.node 102628262880 (.node 102267562320 (.leaf 102195933840) (.leaf 102506323920)) (.node 103193616240 (.leaf 102661518960) (.leaf 103234546800))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 57 91 29797447680) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 101511249840 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 57 91 29797447680) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 104142926160 (.node 103592689200 (.node 103476292920 (.leaf 103359896640) (.leaf 103550363280)) (.node 103846644720 (.leaf 103725713520) (.leaf 104058274320))) (.node 104523859440 (.node 104368664400 (.leaf 104213469360) (.leaf 104439207600)) (.node 104774559120 (.leaf 104735489040) (.leaf 104852507760))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 57 91 29797447680) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 106182506430 (.node 105455029680 (.node 105222237120 (.leaf 105105840840) (.leaf 105280435260)) (.node 105987126960 (.leaf 105975389520) (.leaf 106075809840))) (.node 106519224240 (.node 106314571440 (.leaf 106231004880) (.leaf 106386199920)) (.node 106851785040 (.leaf 106618992480) (.leaf 107084577600))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 57 91 29797447680) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 104856420240 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 57 91 29797447680) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 103301698500 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 57 91 29797447680) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 99269398800 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 57 91 29797447680) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 91400178870 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 57 91 29797447680) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 31260715200 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 57 91 29797447680) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (57 * maximumGapScale : ℕ) 21
      (91 * (maximumGapScale / 10) : ℕ) 3841077240 =
      [0, 10475665200, 40273112880, 40273112880, 43765001280, 48304456200, 49002833880, 63203180040, 73096863840, 74493619200, 85318473240, 85551265800, 87995587680, 88461172800, 98936838000, 99868008240, 107200973880, 107666559000, 108364936680, 114650335800, 129316267080] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 57 91 3841077240 = 29797447680 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 57 91 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 57 91 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 57 91 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 57 91 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 57 91 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 57 91 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 57 91 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 57 91 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 57 91 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 57 91 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 57 91 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 57 91 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 57 91 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 57 91 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 57 91 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 57 91 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 57 91 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 57 91 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 57 91 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 57 91 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 57 91 20 phases = true := by
  decide +kernel

theorem exactSample_57_91 :
    ramseyMaxGap ((57 : ℕ) : ℝ) 21 (((91 : ℕ) : ℝ)/10) =
      ((29797447680 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 57 91 (by decide) 29797447680 3841077240 phases ?_ phasesBound witnessGap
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
