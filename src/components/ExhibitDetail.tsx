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
    window.scrollTo({ top: 0, behavior: "smooth" });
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
      className="mx-auto max-w-[1400px] px-5 sm:px-8 py-8 sm:py-10"
    >
      <div className="flex flex-wrap items-center justify-between gap-4 border-b border-white/8 pb-6">
        <button
          type="button"
          onClick={onBack}
          className="inline-flex items-center gap-2 rounded-full border border-white/15 bg-[#10141C] px-4 py-1.5 text-xs font-medium text-[#F2F5FA] hover:border-[#3B82F6]/60 transition-colors"
        >
          <ArrowLeft size={14} weight="bold" />
          <span>Back to Collection</span>
        </button>

        <div className="flex flex-wrap items-center gap-2.5">
          {exhibit.prUrl && (
            <a
              href={exhibit.prUrl}
              target="_blank"
              rel="noreferrer"
              className="inline-flex items-center gap-1.5 rounded-full border border-white/15 bg-[#10141C] px-3.5 py-1.5 text-xs font-medium text-[#F2F5FA] hover:border-[#3B82F6]/60 transition-colors"
            >
              <span>OMA PR #{exhibit.prNumber}</span>
              <ArrowUpRight size={13} weight="bold" />
            </a>
          )}
          {exhibit.sourceUrl && (
            <a
              href={exhibit.sourceUrl}
              target="_blank"
              rel="noreferrer"
              className="inline-flex items-center gap-1.5 rounded-full border border-white/15 bg-[#10141C] px-3.5 py-1.5 text-xs font-medium text-[#F2F5FA] hover:border-[#3B82F6]/60 transition-colors"
            >
              <span>Original Source</span>
              <ArrowUpRight size={13} weight="bold" />
            </a>
          )}
        </div>
      </div>

      <div className="mt-8 grid grid-cols-1 lg:grid-cols-12 gap-8">
        <div className="lg:col-span-7 flex flex-col">
          <div className="h-[420px] sm:h-[500px] lg:h-[540px] w-full">
            <MuseumCanvas exhibit={exhibit} />
          </div>
        </div>

        <div className="lg:col-span-5 flex flex-col justify-between gap-6">
          <div>
            <div className="flex flex-wrap items-center gap-3">
              <span className="font-mono text-xs font-medium text-[#60A5FA]">
                {exhibit.catalogNumber} · {exhibit.wing}
              </span>
              <StatusBadge status={exhibit.status} claimedElsewhere={exhibit.claimedElsewhere} />
            </div>

            <h1 className="mt-3 text-2xl sm:text-3xl font-semibold tracking-tight leading-tight text-[#F2F5FA]">
              {exhibit.title}
            </h1>

            <p className="mt-2 font-mono text-xs text-[#9AA4B4] break-all">
              {exhibit.filename}
            </p>
          </div>

          <div className="rounded-[2px] border border-white/10 bg-[#10141C] p-5">
            <div className="flex items-center justify-between gap-2 border-b border-white/8 pb-3 mb-4">
              <span className="font-mono text-[11px] uppercase tracking-[0.16em] text-[#9AA4B4]">
                Formal Equation Plaque
              </span>
              <button
                type="button"
                onClick={() => setShowLeanSig((v) => !v)}
                className="inline-flex items-center gap-1.5 rounded-full border border-white/12 bg-[#151B26] px-2.5 py-1 font-mono text-[11px] text-[#9AA4B4] hover:text-[#F2F5FA] transition-colors"
              >
                <Code size={12} weight="bold" />
                <span>{showLeanSig ? "Show KaTeX" : "Lean 4 Type"}</span>
              </button>
            </div>

            {showLeanSig ? (
              <pre className="overflow-x-auto whitespace-pre-wrap break-words font-mono text-xs leading-relaxed text-[#CBD5E1]">
                {exhibit.leanSignature}
              </pre>
            ) : (
              <div className="py-2">
                <DisplayEquation latex={exhibit.equationLatex} />
              </div>
            )}
          </div>

          <div className="grid grid-cols-2 gap-3">
            <div className="rounded-[2px] border border-white/8 bg-[#10141C] p-3.5">
              <div className="text-[11px] font-mono text-[#9AA4B4]">Source</div>
              <div className="mt-1 text-sm font-medium text-[#F2F5FA] truncate">{exhibit.source}</div>
            </div>
            <div className="rounded-[2px] border border-white/8 bg-[#10141C] p-3.5">
              <div className="text-[11px] font-mono text-[#9AA4B4]">Verification</div>
              <div className="mt-1 text-sm font-medium text-[#F2F5FA]">0 sorry · 0 native_decide</div>
            </div>
            <div className="rounded-[2px] border border-white/8 bg-[#10141C] p-3.5">
              <div className="text-[11px] font-mono text-[#9AA4B4]">Proof Size</div>
              <div className="mt-1 text-sm font-medium text-[#F2F5FA]">{exhibit.lineCount} lines ({formatKb(exhibit.fileBytes)})</div>
            </div>
            <div className="rounded-[2px] border border-white/8 bg-[#10141C] p-3.5">
              <div className="text-[11px] font-mono text-[#9AA4B4]">Claim Status</div>
              <div className="mt-1 text-sm font-medium text-[#F2F5FA]">
                {exhibit.status === "merged"
                  ? "Credited on OMA"
                  : exhibit.status === "open_pr"
                  ? "Pending Queue"
                  : exhibit.claimedElsewhere
                  ? "Claimed Elsewhere"
                  : "Unclaimed Locally"}
              </div>
            </div>
          </div>
        </div>
      </div>

      <div className="mt-10 grid grid-cols-1 md:grid-cols-2 gap-6">
        <section className="rounded-[2px] border border-white/8 bg-[#10141C] p-6">
          <h2 className="text-lg font-semibold tracking-tight text-[#F2F5FA] mb-3">
            The Problem
          </h2>
          <MathProse text={exhibit.problemDescription} />
        </section>

        <section className="rounded-[2px] border border-[#3B82F6]/25 bg-[#10141C] p-6">
          <h2 className="text-lg font-semibold tracking-tight text-[#F2F5FA] mb-3">
            Result & Proof Found
          </h2>
          <MathProse text={exhibit.resultDescription} />
        </section>
      </div>

      <section className="mt-8 rounded-[2px] border border-white/8 bg-[#10141C]">
        <div className="flex flex-wrap items-center justify-between gap-4 px-6 py-4 border-b border-white/8">
          <div className="flex items-center gap-2.5">
            <FileCode size={18} className="text-[#60A5FA]" />
            <h2 className="text-sm font-semibold text-[#F2F5FA]">
              Lean 4 Formal Proof Artifact
            </h2>
          </div>

          <div className="flex items-center gap-2">
            {proofOpen && proofCode && (
              <button
                type="button"
                onClick={handleCopyProof}
                className="inline-flex items-center gap-1.5 rounded-full border border-white/15 bg-[#151B26] px-3 py-1.5 text-xs font-medium text-[#F2F5FA] hover:border-[#3B82F6]"
              >
                {copied ? <Check size={14} weight="bold" /> : <Copy size={14} weight="bold" />}
                <span>{copied ? "Copied" : "Copy Source"}</span>
              </button>
            )}
            <button
              type="button"
              onClick={handleToggleProof}
              className="rounded-full bg-[#3B82F6] px-4 py-1.5 text-xs font-medium text-[#FFFFFF] hover:bg-[#2563EB] transition-colors"
            >
              {proofOpen ? "Hide Proof" : "Read Lean 4 Proof"}
            </button>
          </div>
        </div>

        {proofOpen && (
          <div className="max-h-[520px] overflow-auto bg-[#090B0F] p-5">
            {loadingProof ? (
              <p className="font-mono text-xs text-[#9AA4B4]">Loading {exhibit.filename}...</p>
            ) : (
              <pre className="font-mono text-xs leading-relaxed text-[#CBD5E1] whitespace-pre">
                {proofCode}
              </pre>
            )}
          </div>
        )}
      </section>

      <nav className="mt-10 flex items-center justify-between gap-4 border-t border-white/8 pt-6">
        {prevExhibit ? (
          <button
            type="button"
            onClick={() => onSelectExhibit(prevExhibit.slug)}
            className="inline-flex items-center gap-2 rounded-full border border-white/15 bg-[#10141C] px-4 py-2 text-xs font-medium text-[#F2F5FA] hover:border-[#3B82F6]/60 transition-colors"
          >
            <ArrowLeft size={14} weight="bold" />
            <span className="truncate max-w-[160px] sm:max-w-[260px]">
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
            className="inline-flex items-center gap-2 rounded-full border border-white/15 bg-[#10141C] px-4 py-2 text-xs font-medium text-[#F2F5FA] hover:border-[#3B82F6]/60 transition-colors"
          >
            <span className="truncate max-w-[160px] sm:max-w-[260px]">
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
