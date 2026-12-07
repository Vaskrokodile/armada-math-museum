import { useEffect, useState } from "react";
import { motion } from "motion/react";
import {
  ArrowLeft,
  ArrowRight,
  ArrowUpRight,
  Check,
  Code,
  Copy,
  FileCode,
} from "@phosphor-icons/react";
import type { Exhibit } from "../types/exhibit";
import { MuseumCanvas } from "../three/MuseumCanvas";
import { DisplayEquation, MathProse } from "./MathText";
import { StatusBadge } from "./StatusBadge";

interface ExhibitDetailProps {
  exhibit: Exhibit;
  prevExhibit: Exhibit | null;
  nextExhibit: Exhibit | null;
  onBack: () => void;
  onSelectExhibit: (slug: string) => void;
}

export function ExhibitDetail({
  exhibit,
  prevExhibit,
  nextExhibit,
  onBack,
  onSelectExhibit,
}: ExhibitDetailProps) {
  const [showLeanSig, setShowLeanSig] = useState(false);
  const [proofCode, setProofCode] = useState<string | null>(null);
  const [proofOpen, setProofOpen] = useState(false);
  const [loadingProof, setLoadingProof] = useState(false);
  const [copied, setCopied] = useState(false);

  useEffect(() => {
    setShowLeanSig(false);
    setProofCode(null);
    setProofOpen(false);
    setCopied(false);
    window.scrollTo({ top: 0, left: 0, behavior: "instant" });
  }, [exhibit.slug]);

  const handleToggleProof = async () => {
    if (proofOpen) {
      setProofOpen(false);
      return;
    }
    setProofOpen(true);
    if (proofCode !== null) return;
    setLoadingProof(true);
    try {
      const resp = await fetch(exhibit.proofPath);
      const txt = await resp.text();
      setProofCode(txt);
    } catch {
      setProofCode(`-- Unable to load ${exhibit.proofPath}`);
    } finally {
      setLoadingProof(false);
    }
  };

  const handleCopyProof = async () => {
    if (!proofCode) return;
    await navigator.clipboard.writeText(proofCode);
    setCopied(true);
    setTimeout(() => setCopied(false), 1800);
  };

  const formatKb = (bytes: number) =>
    bytes >= 1024 ? `${(bytes / 1024).toFixed(1)} KB` : `${bytes} B`;

  return (
    <motion.main
      key={exhibit.slug}
      initial={{ opacity: 0, y: 8 }}
      animate={{ opacity: 1, y: 0 }}
      transition={{ duration: 0.35, ease: "easeOut" }}
      className="mx-auto max-w-[1400px] px-6 sm:px-10 py-8 sm:py-12"
    >
      {/* Top return & external references */}
      <div className="flex flex-wrap items-center justify-between gap-4 pb-8">
        <button
          type="button"
          onClick={onBack}
          className="inline-flex items-center gap-2 text-xs font-medium text-[#111111] hover:text-[#D9381E] transition-colors"
        >
          <ArrowLeft size={14} weight="bold" />
          <span>Exhibition Index</span>
        </button>

        <div className="flex flex-wrap items-center gap-4">
          {exhibit.prUrl && (
            <a
              href={exhibit.prUrl}
              target="_blank"
              rel="noreferrer"
              className="inline-flex items-center gap-1 border border-[#111111]/20 px-3 py-1.5 text-xs font-medium text-[#111111] hover:border-[#111111] transition-colors"
            >
              <span>OMA PR #{exhibit.prNumber}</span>
              <ArrowUpRight size={12} weight="bold" />
            </a>
          )}
          {exhibit.sourceUrl && (
            <a
              href={exhibit.sourceUrl}
              target="_blank"
              rel="noreferrer"
              className="inline-flex items-center gap-1 border border-[#111111]/20 px-3 py-1.5 text-xs font-medium text-[#111111] hover:border-[#111111] transition-colors"
            >
              <span>Original Source</span>
              <ArrowUpRight size={12} weight="bold" />
            </a>
          )}
        </div>
      </div>

      {/* Atelier Meridian asymmetric monograph title split */}
      <div className="grid grid-cols-1 lg:grid-cols-12 items-end gap-6 pb-5">
        <div className="lg:col-span-5 flex flex-wrap items-center gap-3">
          <span className="border border-[#111111]/45 px-2.5 py-0.5 text-[11px] font-medium text-[#111111]">
            {exhibit.wing}
          </span>
          <span className="font-mono text-xs text-[#525252]">{exhibit.catalogNumber}</span>
          <StatusBadge status={exhibit.status} claimedElsewhere={exhibit.claimedElsewhere} />
        </div>

        <div className="lg:col-span-7">
          <h1 className="text-3xl sm:text-5xl font-normal tracking-[-0.03em] leading-[1.08] text-[#111111]">
            {exhibit.title}
          </h1>
          <p className="mt-2 font-mono text-xs text-[#737373] break-all">
            {exhibit.filename}
          </p>
        </div>
      </div>

      <div className="border-t border-[#111111]" />

      {/* Interactive 3D White-Cube Exhibition Room */}
      <div className="mt-8 h-[420px] sm:h-[500px] lg:h-[560px] w-full bg-[#F3F3F1]">
        <MuseumCanvas exhibit={exhibit} />
      </div>

      {/* Full-width Architectural Equation Plaque */}
      <div className="mt-8 border-y border-[#111111]/15 bg-[#FAFAFA] px-6 sm:px-10 py-8">
        <div className="flex items-center justify-between gap-4 mb-4">
          <span className="font-mono text-[11px] uppercase tracking-[0.16em] text-[#525252]">
            Formal Equation Plaque
          </span>
          <button
            type="button"
            onClick={() => setShowLeanSig((v) => !v)}
            className="inline-flex items-center gap-1.5 border border-[#111111]/20 bg-white px-3 py-1 font-mono text-[11px] text-[#111111] hover:border-[#111111] transition-colors"
          >
            <Code size={12} weight="bold" />
            <span>{showLeanSig ? "Show KaTeX" : "Lean 4 Type"}</span>
          </button>
        </div>

        {showLeanSig ? (
          <pre className="overflow-x-auto whitespace-pre-wrap break-words font-mono text-xs leading-relaxed text-[#262626] py-2">
            {exhibit.leanSignature}
          </pre>
        ) : (
          <div className="py-2 text-center">
            <DisplayEquation latex={exhibit.equationLatex} />
          </div>
        )}
      </div>

      {/* Two-column Curatorial Notes */}
      <div className="mt-10 grid grid-cols-1 md:grid-cols-2 gap-10">
        <section className="pt-2">
          <div className="font-mono text-[11px] text-[#737373] mb-2">01 / The Problem</div>
          <h2 className="text-xl font-medium tracking-tight text-[#111111] mb-3">
            Conjecture & Formulation
          </h2>
          <MathProse text={exhibit.problemDescription} />
        </section>

        <section className="border-l-2 border-[#D9381E] pl-6 pt-2">
          <div className="font-mono text-[11px] text-[#D9381E] mb-2">02 / Result & Proof Found</div>
          <h2 className="text-xl font-medium tracking-tight text-[#111111] mb-3">
            Verified Lean 4 Solution
          </h2>
          <MathProse text={exhibit.resultDescription} />
        </section>
      </div>

      {/* 4-column Architectural Provenance Strip */}
      <div className="mt-10 grid grid-cols-2 lg:grid-cols-4 border-y border-[#111111]/15 divide-y lg:divide-y-0 lg:divide-x divide-[#111111]/15">
        <div className="py-4 lg:pr-6">
          <div className="font-mono text-[11px] text-[#737373]">Source Corpus</div>
          <div className="mt-1 text-sm font-medium text-[#111111]">{exhibit.source}</div>
        </div>
        <div className="py-4 lg:px-6">
          <div className="font-mono text-[11px] text-[#737373]">Formal Verification</div>
          <div className="mt-1 text-sm font-medium text-[#111111]">0 sorry · 0 native_decide</div>
        </div>
        <div className="py-4 lg:px-6">
          <div className="font-mono text-[11px] text-[#737373]">Proof Artifact Size</div>
          <div className="mt-1 text-sm font-medium text-[#111111]">
            {exhibit.lineCount} lines ({formatKb(exhibit.fileBytes)})
          </div>
        </div>
        <div className="py-4 lg:pl-6">
          <div className="font-mono text-[11px] text-[#737373]">Registry Status</div>
          <div className="mt-1 text-sm font-medium text-[#111111]">
            {exhibit.status === "merged"
              ? "Merged & Credited on OMA"
              : exhibit.status === "open_pr"
              ? "Open PR in Queue"
              : exhibit.claimedElsewhere
              ? "Claimed Elsewhere Upstream"
              : "Unclaimed Local Archive"}
          </div>
        </div>
      </div>

      {/* Lean 4 Proof Folio */}
      <section className="mt-10 border border-[#E2E2DF] bg-[#FAFAFA]">
        <div className="flex flex-wrap items-center justify-between gap-4 px-6 py-4">
          <div className="flex items-center gap-2.5">
            <FileCode size={17} className="text-[#111111]" />
            <h2 className="text-sm font-medium text-[#111111]">Lean 4 Proof Manuscript</h2>
          </div>

          <div className="flex items-center gap-2">
            {proofOpen && proofCode && (
              <button
                type="button"
                onClick={handleCopyProof}
                className="inline-flex items-center gap-1.5 border border-[#111111]/20 bg-white px-3 py-1.5 text-xs font-medium text-[#111111] hover:border-[#111111]"
              >
                {copied ? <Check size={13} weight="bold" /> : <Copy size={13} weight="bold" />}
                <span>{copied ? "Copied" : "Copy Source"}</span>
              </button>
            )}
            <button
              type="button"
              onClick={handleToggleProof}
              className="bg-[#111111] px-4 py-1.5 text-xs font-medium text-white hover:bg-[#D9381E] transition-colors"
            >
              {proofOpen ? "Hide Proof" : "Read Lean 4 Proof"}
            </button>
          </div>
        </div>

        {proofOpen && (
          <div className="max-h-[520px] overflow-auto border-t border-[#E2E2DF] bg-[#F5F5F3] p-5">
            {loadingProof ? (
              <p className="font-mono text-xs text-[#525252]">Loading {exhibit.filename}...</p>
            ) : (
              <pre className="font-mono text-xs leading-relaxed text-[#18181B] whitespace-pre">
                {proofCode}
              </pre>
            )}
          </div>
        )}
      </section>

      {/* Exhibit Pagination */}
      <nav className="mt-12 flex items-center justify-between gap-4 border-t border-[#111111]/15 pt-6">
        {prevExhibit ? (
          <button
            type="button"
            onClick={() => onSelectExhibit(prevExhibit.slug)}
            className="inline-flex items-center gap-2 text-xs font-medium text-[#111111] hover:text-[#D9381E] transition-colors"
          >
            <ArrowLeft size={14} weight="bold" />
            <span className="truncate max-w-[180px] sm:max-w-[300px]">
              {prevExhibit.catalogNumber} · {prevExhibit.title}
            </span>
          </button>
        ) : (
          <div />
        )}

        {nextExhibit ? (
          <button
            type="button"
            onClick={() => onSelectExhibit(nextExhibit.slug)}
            className="inline-flex items-center gap-2 text-xs font-medium text-[#111111] hover:text-[#D9381E] transition-colors"
          >
            <span className="truncate max-w-[180px] sm:max-w-[300px]">
              {nextExhibit.catalogNumber} · {nextExhibit.title}
            </span>
            <ArrowRight size={14} weight="bold" />
          </button>
        ) : (
          <div />
        )}
      </nav>
    </motion.main>
  );
}
